/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnSchedule
public import ATSP.Runtime.RecordSize

/-! # Origins and binary sizes of the splits in a typed schedule

Each live region keeps a direct query against the original amounts.
The bound therefore holds for both rules and for any saved walk data.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return.Schedule
open Finset Prices Deletion Rank Local Reach
open Process (Flow Flags splitLength afterLength)
open ATSP.Runtime.Compact (Bits)

variable {V : Type} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {A : Finset (Finset V)} {L : List V}
    {π : V → ℚ} {c : DirectedMetric V} {solver : Optimize.Solver}
    {K : Node x Y → Amount V → Prop → Type} [BoxLP.Order V]
    {k : ℕ}

theorem source (ha : Active A Y) (correct : Optimize.Correct solver)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule K) (S : Finset V) (hs : S.Nonempty)
    (φ : Flow V) (hr : Ready x Y S φ) (ok : Flags V)
    (n : ℕ) (fuel : Fintype.card V ≤ n + S.card)
    (orig : ∀ W, ∃ U, φ W = SplitLP.atVisit solver x U W)
    (W : Finset V) (hw : W ∈ retained Y univ) :
    let r := execute ha correct h hx full pick S hs φ hr ok n fuel
    ∃ U, r.F.φ W = SplitLP.atVisit solver x U W := by
  dsimp only
  induction n generalizing S φ ok with
  | zero =>
    have done : S = univ := eq_univ_of_card S (by
      rw [Nat.zero_add] at fuel
      exact le_antisymm (card_le_univ S) fuel)
    subst S
    exact (orig W).imp fun _ h' =>
      ((execute ha correct h hx full pick univ hs φ hr ok 0 fuel).agree W hw).trans h'
  | succ n ih =>
    by_cases done : S = univ
    · subst S
      exact (orig W).imp fun _ h' =>
        ((execute ha correct h hx full pick univ hs φ hr ok (n+1) fuel).agree W hw).trans h'
    rw [execute.eq_def ha correct h hx full pick S hs φ hr ok (n+1) fuel]
    rw [dite_eq_right done]
    apply ih
    intro D
    unfold Process.extend
    split
    · exact orig D
    · exact ⟨_,rfl⟩

theorem lower_bits (ha : Active A Y) (E : BoxLP.Enumeration)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule K) (hs : S.Nonempty) (bits : ∀ a, Bits (x a) k) :
    let r := run ha (BoxLP.correct E) h hx full pick hs
    ∀ i a, Bits (r.F.lower i a) (splitLength (Fintype.card V) k) := by
  let r := run ha (BoxLP.correct E) h hx full pick hs
  dsimp only
  intro i a
  have hw := retained_mono Y (subset_univ _) (r.F.owner i).1
  obtain ⟨U,hu⟩ := source ha (BoxLP.correct E) h hx full pick S hs _
    (SplitLP.ready (BoxLP.correct E) hx h S) (fun _ _ => true) (Fintype.card V)
    (Nat.le_add_right _ _) (fun _ => ⟨S,rfl⟩) (r.F.W i) hw
  change r.F.lower i = _ at hu
  rw [hu]
  exact Process.split_bits E bits U _ a

theorem adjusted_bits (ha : Active A Y) (E : BoxLP.Enumeration)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (full : ∀ i, i ∈ L)
    (pick : Rule K) (hs : S.Nonempty) (bits : ∀ a, Bits (x a) k) :
    let r := run ha (BoxLP.correct E) h hx full pick hs
    let F := Optimize.adjusted (BoxLP.solver E) (BoxLP.correct E) r.F
    ∀ i a, Bits (F.lower i a) (afterLength (Fintype.card V) k) :=
  let r := run ha (BoxLP.correct E) h hx full pick hs
  Optimize.adjusted_bits (k := k + splitLength (Fintype.card V) k) E r.F
    (fun e => (bits e).mono (Nat.le_add_right _ _))
    (fun j e => (lower_bits ha E h hx full pick hs bits j e).mono (Nat.le_add_left _ _))

end ATSP.Runtime.Return.Schedule
