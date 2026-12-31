/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeSchedule

/-! # The common threshold set, rational sort, and both one-sided tests -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled Scale

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}
    {Q : Ω → Finset ℚ} {q : Ω → Test}

theorem flow_at_time (o : Bool) (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun u => (I u).val)) :
    HasGraph e (fun u => lowerAt (G u) (I u) o) := by
  have hb : HasGraph e (fun u => (G u).lower (I u)) :=
    hx.fst.pair (record_time hg hi).snd.snd.snd.fst
  cases o
  · exact hb
  · exact EulerPaths.transpose_time (EulerPaths.difference_time hx hb)

theorem masses_time (o : Bool) (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => Local.input (G u) (I u) o) ∧ Runs e (fun u => Local.exit (G u) (I u) o) :=
  boundary_time (flow_at_time o hx hg hi) (T := fun u => (w u (I u)).zone) (record_time hg hi).snd.fst

theorem single_side_time (o : Bool) (hx : HasGraph e x) (hg : HasRecords e G) :
    HasSet e (fun _ => number)
      (fun u => Finset.univ.image fun i => 1 / Local.exit (G u) i o) := by
  let V := fun u => (Finset.univ : Finset (Fin (l u)))
  let z := setRead V e (fun u => vertex (l u))
  have hi : Runs z (fun u => u.item.val) := HasSet.item
  have he := (masses_time (e := z) (G := fun v => G v.w)
    (I := fun v => v.item) o hx.capture hg.capture hi).2
  exact (vertices (count_time hg)).image (fun u i => 1 / Local.exit (G u) i o)
    ((Runs.const 1).div he)

theorem thresholds_time (hx : HasGraph e x) (hg : HasRecords e G) :
    HasSet e (fun _ => number) (fun u => thresholds (G u)) := by
  apply ((single_side_time false hx hg).union (single_side_time true hx hg)).congr
  intro u
  apply congrArg (pack number)
  ext a
  simp only [thresholds,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨(i,false),hi⟩
    · exact ⟨(i,true),hi⟩
  · rintro ⟨⟨i,b⟩,hi⟩
    cases b
    · exact Or.inl ⟨i,hi⟩
    · exact Or.inr ⟨i,hi⟩

theorem pattern_time (hq : HasSet e (fun _ => number) Q) (h : Runs e q) :
    HasSet e (fun _ => number) (fun u => patternQ (Q u) (q u)) := by
  have hi : Runs (setRead Q e (fun _ => number)) (fun v => v.item) := HasSet.item
  exact hq.filter (fun u r => (q u).1 < r ∨ (q u).2 = true ∧ (q u).1 = r)
    ((h.fst.capture.lt hi).disj (h.snd.test.capture.conj (h.fst.capture.equal hi)))

theorem numeric_time (hq : HasSet e (fun _ => number) Q) :
    Runs e (fun u => (Q u).sort (· ≤ ·)) := by
  have hi : Runs (setRead Q e (fun _ => number)) (fun v => v.item) := HasSet.item
  apply (hq.scan.sort (fun _ r => r) hi).congr
  intro u
  have ho : (ATSP.Machine.ordered number (Q u) : Multiset ℚ) = (Q u).val := by
    exact congrArg Finset.val ((List.toFinset_eq (ordered_nodup number (Q u))).trans (ordered_set _ _))
  rw [Finset.sort,← ho,Multiset.coe_sort]
  exact List.map_id _

theorem candidates_time (hq : HasSet e (fun _ => number) Q) :
    Runs e (fun u => candidates (Q u)) := by
  have hi : Runs (setRead Q e (fun _ => number)) (fun v => v.item) := HasSet.item
  have hh : HasSet e (fun _ => number) (fun u => interior (Q u)) :=
    hq.filter (fun _ r => 2 < r ∧ r ≤ 3) (((Runs.const 2).lt hi).conj (hi.le (.const 3)))
  have L := numeric_time hh
  exact (Runs.const (3,false)).cons
    ((L.select (fun _ r => (r,false)) (Runs.slot.pair (.const false))).append
      (L.select (fun _ r => (r,true)) (Runs.slot.pair (.const true))))

end ATSP.Runtime.GateTape
