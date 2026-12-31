/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPicker
public import ATSP.Runtime.OptionPickerBlock
public import ATSP.Runtime.ReturnTimeSchedule

/-! # The computed short selector projects the typed schedule -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
open Rank Local Prices Deletion
open Finset
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}
variable {d : ℚ} {π : V m → ℚ} {c : DirectedMetric (V m)}
    {i j : V m}
open ShortPick
attribute [local irreducible] Return.fromBlock ShortPick.trial

theorem short_projects (full : ∀ i, i ∈ L) (ha : Reach.Active As.toFinset Y)
    (hy : ∀ U, ReturnTime.raw book (Machine.pack (vertex m) U.val) = Y U)
    (he : edge = ATSP.Path.toll Y)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) :
    Return.Schedule.Projects (Return.shortRule full ha he (BoxLP.correct BoxLP.standard)
      h hx none) (short L full x edge As book) := by
  intro S T ht proper W φ sp sub b
  unfold Return.shortRule
  dsimp only
  split
  · next hf =>
    have need := (Return.large_iff (φ := φ) full he h.nonneg ht).mp hf.2
    rw [short,ite_eq_left hf,trial_eq full ha hy he h hx ht proper sp.nonneg sp.le
      (sp.input_le_exit sub) need ∅ false]
  · next hf =>
    split
    · next hb =>
      have need := (Return.large_iff (φ := rev (x-φ)) full he h.nonneg (reverse_block ht)).mp hb.2
      have sr := sp.reversed hx
      rw [short,ite_eq_right hf,ite_eq_left hb,trial_eq full ha hy he
        (reverse_system h hx) (rev_feasible hx) (reverse_block ht) proper sr.nonneg sr.le
        (sr.input_le_exit sub) need ∅ false]
      rfl
    · next hb =>
      rw [short,ite_eq_right hf,ite_eq_right hb]

end ATSP.Runtime.OptionTape
