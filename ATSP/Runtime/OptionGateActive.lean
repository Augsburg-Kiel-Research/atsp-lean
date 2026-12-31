/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateNode

/-! # Subdivided graphs. Exact active branch selection -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 350000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local OfferLP BoxLP Gate Deletion

variable {m k : ℕ} {S T : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}
    {f : Fin k → Node a Y} {F : Control f T} {P : Finset ℚ} {i : Fin k}
    {d : Data (V m)} {σ τ C : ℚ}

def prepared (p : ActivePlan F i P σ τ C) := (p.b,rates p.a,plan p.p)

def light (F : Control f T) (i : Fin k) (j : Bool × Bool) : Mode (V m) :=
  .low j.1 (F.d i) j.2

theorem light_exists (live : Live F i P σ τ C) (h : low F P i) :
    ∃ j ∈ Gate.sides, ∃ u : Offer (f i) (F.lower i) σ τ C, (light F i j).Accepts u.p := by
  obtain ⟨u,_,hu⟩ := live
  obtain ⟨b,hb⟩ := hu h
  obtain ⟨a,ha⟩ := (Mode.reservation_iff u.p).mp hb
  exact ⟨(b,a),in_sides _ _,u,ha⟩

theorem heavy_exists (live : Live F i P σ τ C) (h : ¬low F P i) :
    ∃ _ ∈ [()], ∃ u : Offer (f i) (F.lower i) σ τ C, (Mode.high false).Accepts u.p := by
  obtain ⟨u,hu,_⟩ := live
  exact ⟨(),by simp,u,hu h⟩

attribute [local irreducible] Gate.quote

theorem active_light (o : Oracle (V m)) (hz : Valid (f i) d) (v : ValidPattern F P σ τ) (live : Live F i P σ τ C)
    (h : low F P i) :
    prepared (Gate.active o hz v live) = chosen Prod.fst
      (Gate.quote o hz v.pos.le Gate.sides (light F i) (light_exists live h)) := by
  rw [Gate.active,dite_eq_left h]
  rfl

theorem active_heavy (o : Oracle (V m)) (hz : Valid (f i) d) (v : ValidPattern F P σ τ) (live : Live F i P σ τ C)
    (h : ¬low F P i) :
    prepared (Gate.active o hz v live) = chosen (fun _ => true)
      (Gate.quote o hz v.pos.le [()] (fun _ => .high false) (heavy_exists live h)) := by
  rw [Gate.active,dite_eq_right h]
  rfl

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {J : ∀ u, Fin (l u)} {Z : ∀ u, Data (V (n u))}
    {s t b : Ω → ℚ} {Q : Ω → Finset ℚ}

theorem active_time (hz : ∀ u, Valid (w u (J u)) (Z u)) (v : ∀ u, ValidPattern (G u) (Q u) (s u) (t u))
    (live : ∀ u, Live (G u) (J u) (Q u) (s u) (t u) (b u))
    (hn : Runs e (fun u => node (w u (J u)) (Z u) (s u) (t u) (b u)))
    (hφ : HasGraph e (fun u => (G u).lower (J u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q) :
    Runs e (fun u => prepared (Gate.active (oracle (n u)) (hz u) (v u) (live u))) := by
  let L := fun u => low (G u) (Q u) (J u)
  have bd := boundary_time hφ (T := fun u => (w u (J u)).zone) hn.snd.snd.fst
  have he := bd.2
  have test : Runs e (fun u => decide (lowAt ((G u).e (J u)) (Q u))) :=
    (he.equal (.const 0)).disj (hq.mem (i := fun u => 1 / (G u).e (J u))
      ((Runs.const 1).div he))
  refine Runs.split test ?_ ?_
  · have hm (j : Bool × Bool) (_ : j ∈ Gate.sides) :
        Runs (fun u : Subtype L => e u) (fun u => mode (light (G u) (J u) j)) :=
      (Runs.const 1).pair ((Runs.const j.1).pair
        ((bd.1.reindex Subtype.val).pair (.const (j.2,[]))))
    apply (node_quote (Ω := Subtype L) (modes := fun u => light (G u) (J u)) Prod.fst
      (fun u => hz u) (fun u => (v u).pos.le) (fun u => light_exists (live u) u.property)
      (hn.reindex Subtype.val) (hφ.reindex Subtype.val) hm).congr
    exact fun u => (active_light (oracle _) (hz u) (v u) (live u) u.property).symm
  · apply (node_quote (Ω := {u // ¬L u}) (modes := fun _ _ => .high false)
      (fun _ : Unit => true) (fun u => hz u) (fun u => (v u).pos.le)
      (fun u => heavy_exists (live u) u.property)
      (hn.reindex Subtype.val) (hφ.reindex Subtype.val) (fun _ _ => .const _)).congr
    exact fun u => (active_heavy (oracle _) (hz u) (v u) (live u) u.property).symm

end ATSP.Runtime.OptionGate
