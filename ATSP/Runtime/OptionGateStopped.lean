/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateActive
import Mathlib.Tactic.Linarith

/-! # Subdivided graphs. A sleeping vertex receives its own plan with the ancestor's reservations -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 350000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local OfferLP BoxLP Gate Deletion

variable {m k : ℕ} {S T : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}
    {f : Fin k → Node a Y} {F : Control f T} {P : Finset ℚ} {i j : Fin k}
    {d : Data (V m)} {σ τ C : ℚ} {r : Line}

def ticket {H : Node a Y} (p : Site H σ τ C) := (OptionTape.vector p.φ,rates p.a,plan p.p)

def blocked (u : ActivePlan F i P σ τ C) (j : Fin k) (_ : Unit) : Mode (V m) :=
  .stopped u.b (u.upper (f j).zone)

theorem stopped_exists (u : ActivePlan F i P σ τ C)
    (v : ValidPattern F P σ τ) (h : Shut F P i j) (hr : Oriented F j r) :
    ∃ k ∈ [()], ∃ p : Offer (f j) 0 σ τ (evalAt r P σ), (blocked u j k).Accepts p.p := by
  have hm : ∑ a, u.reserved a ≤ 1 - τ := by
    unfold ActivePlan.reserved
    rw [(u.res h.2.1).mass]
    linarith only [(F.mass i).2,(v.active i h.2.1).1,v.half]
  obtain ⟨t,only,free⟩ := hr.stopped v h.sleep u.b u.reserved
    (fun a => Finset.sum_nonneg fun _ _ => u.p.arrive_nn _ _) u.bound hm
  refine ⟨(),by simp,t,only,fun q => ?_⟩
  rw [ActivePlan.upper]
  split
  next ht =>
    rcases q with ⟨b,l,a⟩
    change b = u.b ∧ l = false at ht
    obtain ⟨rfl,rfl⟩ := ht
    exact free a
  next => exact t.p.space _

attribute [local irreducible] Gate.quote

theorem stopped_eq (o : Oracle (V m)) (u : ActivePlan F i P σ τ C) (hz : Valid (f j) d)
    (v : ValidPattern F P σ τ) (h : Shut F P i j) (hr : Oriented F j r) :
    ticket (u.stopped o hz v h hr).val =
      (OptionTape.vector (0 : Amount (V m)),
       (chosen (fun _ => true) (Gate.quote o hz v.pos.le [()] (blocked u j)
         (stopped_exists u v h hr))).2) := rfl

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)} {Z : ∀ u, Data (V (n u))}
    {s t b : Ω → ℚ} {Q : Ω → Finset ℚ} {rule : Ω → Line}

theorem stopped_time (u : ∀ v, ActivePlan (G v) (I v) (Q v) (s v) (t v) (b v))
    (hz : ∀ v, Valid (w v (J v)) (Z v)) (valid : ∀ v, ValidPattern (G v) (Q v) (s v) (t v))
    (h : ∀ v, Shut (G v) (Q v) (I v) (J v)) (hr : ∀ v, Oriented (G v) (J v) (rule v))
    (hn : Runs e (fun v => node (w v (J v)) (Z v) (s v) (t v) (evalAt (rule v) (Q v) (s v))))
    (hu : Runs e (fun v => prepared (u v))) :
    Runs e (fun v => ticket ((u v).stopped (oracle (n v)) (hz v) (valid v) (h v) (hr v)).val) := by
  have hx : HasGraph e x := hn.fst
  have hc := ceilings_time (p := fun v => (u v).p) hx
    (D := fun v => (w v (J v)).zone) hn.snd.snd.fst hu.snd.snd hu.fst
  have hm : Runs e (fun v => mode (blocked (u v) (J v) ())) :=
    (Runs.const 2).pair (hu.fst.pair ((Runs.const 0).pair ((Runs.const false).pair hc)))
  have ht := node_quote (modes := fun v => blocked (u v) (J v)) (fun _ => true) hz
    (fun v => (valid v).pos.le) (fun v => stopped_exists (u v) (valid v) (h v) (hr v))
    hn (zero_time hx.fst) (fun _ _ => hm)
  exact ((zero_time hx.fst).snd.pair ht.snd).congr fun v =>
    (stopped_eq (oracle _) (u v) (hz v) (valid v) (h v) (hr v)).symm

end ATSP.Runtime.OptionGate
