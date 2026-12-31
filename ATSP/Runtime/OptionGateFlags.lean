/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateNode
public import ATSP.Runtime.GateCache

/-! # Subdivided graphs. Computing activation and the low ancestor from the stored schedule -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local Gate Deletion Scaled

variable {m k : ℕ} {S T : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}
    {f : Fin k → Node a Y}

def entry (F : Control f T) (i : Fin k) :=
  ((m,OptionTape.vector (F.lower i)),pack (vertex m) (F.W i),pack (vertex m) (f i).zone)

def schedule (F : Control f T) := (k,(List.finRange k).map (entry F))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}
    {Q : Ω → Finset ℚ}

theorem entry_time (hg : Runs e (fun u => schedule (G u))) (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => entry (G u) (I u)) :=
  (hg.snd.get hi (fun u => by simp [schedule])).congr fun _ => by simp [schedule]

theorem low_time (hg : Runs e (fun u => schedule (G u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q) (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => decide (lowAt ((G u).e (I u)) (Q u))) := by
  have ht := entry_time hg hi
  have he := (boundary_time (x := fun u => (G u).lower (I u)) (T := fun u => (w u (I u)).zone)
    ht.fst ht.snd.snd).2
  exact (he.equal (.const 0)).disj (hq.mem (i := fun u => 1 / (G u).e (I u))
    ((Runs.const 1).div he))

theorem above_time (hg : Runs e (fun u => schedule (G u)))
    (hi : Runs e (fun u => (I u).val)) (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => decide ((G u).Above (I u) (J u))) := by
  have a := entry_time hg hi
  have b := entry_time hg hj
  have aa : HasVertices e (fun u => (G u).W (I u)) := a.snd.fst
  have ab : HasVertices e (fun u => (w u (J u)).zone) := b.snd.snd
  exact (hi.ltN hj).conj ((aa.eq (t := fun u => (G u).W (J u)) b.snd.fst).conj
    (ab.subset (t := fun u => (w u (I u)).zone) a.snd.snd))


theorem enabled_time (hg : Runs e (fun u => schedule (G u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q) (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => enabled (G u) (J u) (Q u) false) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  have hp := above_time (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) (J := fun v => J v.w) hg.capture hi hj.capture
  have ht := low_time (Ω := Cursor L) (G := fun v => G v.w) (Q := fun v => Q v.w)
    (I := fun v => v.item) hg.capture hq.capture hi
  apply ((GateTape.verts (n := l) hg.fst).all
    (fun u i => decide ((G u).Above i (J u) → ¬lowAt ((G u).e i) (Q u))) (hp.imp ht.compl)).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq,enabled_eq]
  exact ⟨fun h i => h i (List.mem_finRange i),fun h i _ => h i⟩

theorem blocked_by_time (hg : Runs e (fun u => schedule (G u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q)
    (hi : Runs e (fun u => (I u).val)) (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => decide (enabled (G u) (I u) (Q u) false = true ∧
      lowAt ((G u).e (I u)) (Q u) ∧ (G u).Above (I u) (J u))) :=
  (enabled_time hg hq hi).test.conj ((low_time hg hq hi).conj (above_time hg hi hj))


theorem unique_head {l : List ℕ} {a : ℕ} (h : a ∈ l) (hu : ∀ b ∈ l, b = a) :
    l.headD 0 = a := by
  cases l with
  | nil => simp at h
  | cons x _ => exact hu x List.mem_cons_self

theorem ancestor_time (hg : Runs e (fun u => schedule (G u)))
    (hq : HasSet e (fun _ => Function.Embedding.refl ℚ) Q)
    (hj : Runs e (fun u => (J u).val))
    (h : ∀ u, Shut (G u) (Q u) (I u) (J u)) :
    Runs e (fun u => (I u).val) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  have ht := blocked_by_time (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) (J := fun v => J v.w) hg.capture hq.capture hi hj.capture
  let f := fun u i => decide (enabled (G u) i (Q u) false = true ∧
    lowAt ((G u).e i) (Q u) ∧ (G u).Above i (J u))
  have ok (u : Ω) (i : Fin (l u)) : f u i = true ↔ Shut (G u) (Q u) i (J u) := by
    simp only [f,decide_eq_true_eq,enabled_eq,Shut,Local.low]
  apply (Runs.headD ((GateTape.verts (n := l) hg.fst).filter f ht) (.const 0)).congr
  intro u
  apply unique_head
  · exact List.mem_map.mpr ⟨I u,List.mem_filter.mpr
      ⟨List.mem_finRange _,(ok u _).mpr (h u)⟩,rfl⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact congrArg Fin.val (((ok u i).mp (List.mem_filter.mp hi).2).unique (h u))

end ATSP.Runtime.OptionGate
