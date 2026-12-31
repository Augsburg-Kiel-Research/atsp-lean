/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionSaved
public import ATSP.Runtime.OptionPickerBlock

/-! # Origin of every short tariff in the typed deletion run -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path Rank Local Prices Deletion
open Return (Saved)
open Return.Schedule (Invariant Preserved AllSaved)
open Finset
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}
variable {g : Node x Y} {a : Prop} {π : V m → ℚ} {c : DirectedMetric (V m)}

def atEntry (As : List (Finset (V m))) (e : Saved g φ a)
    (Q : Finset ℚ) (o : Bool) (base : ℚ × ℚ) : ℚ × ℚ :=
  match e with
  | .regular .. => base
  | .forward _ d .. => Return.specialRates As.toFinset d Q o
  | .backward _ d .. => Return.specialRates As.toFinset d Q (!o)

def replay (L : List (V m)) (full : ∀ i, i ∈ L) (x φ : Amount (V m))
    (edge : V m → V m → ℚ) (As : List (Finset (V m))) (S T : Finset (V m))
    (book : Pricing.Ledger) (Q : Finset ℚ) (o : Bool) (b : Bool) (base : ℚ × ℚ) : ℚ × ℚ :=
  if b = true ∧ Return.large L x φ T edge = true then
    (trial L full x φ edge As S T book Q o).2
  else if b = true ∧ Return.large L (rev x) (rev (x-φ)) T edge = true then
    (trial L full (rev x) (rev (x-φ)) edge As S T book Q (!o)).2
  else base

def faithful (L : List (V m)) (full : ∀ i, i ∈ L) (x : Amount (V m))
    (edge : V m → V m → ℚ) (As : List (Finset (V m))) (book : Pricing.Ledger)
    (Y : Prices.Shore ({none} : Finset (V m)) → ℚ) :
    Invariant (Saved (x := x) (Y := Y)) :=
  fun {g φ a} e => ∀ b, (a ↔ b = true) → ∀ Q o base,
    replay L full x φ edge As g.prior g.zone book Q o b base = atEntry As e Q o base

def onStep (H : Invariant (Saved (x := x) (Y := Y))) {ht : Block x Y S T} {b : Bool}
    (z : Return.Schedule.Step (Saved (x := x) (Y := Y)) ht φ b) := H z.entry

attribute [local irreducible] Return.fromBlock trial

theorem rule_faithful (full : ∀ i, i ∈ L) (ha : Reach.Active As.toFinset Y)
    (hy : ∀ U, ReturnTime.raw book (Machine.pack (vertex m) U.val) = Y U)
    (he : edge = ATSP.Path.toll Y)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) :
    Preserved (faithful L full x edge As book Y)
      (Return.shortRule full ha he (BoxLP.correct BoxLP.standard) h hx none) := by
  intro S T ht proper W φ sp sub b
  change onStep (faithful L full x edge As book Y)
    (Return.shortRule full ha he (BoxLP.correct BoxLP.standard) h hx none
      S T ht proper W φ sp sub b)
  unfold Return.shortRule
  dsimp only
  split
  · next hf =>
    intro b' hb' Q o base
    obtain rfl : b = b' := Bool.eq_iff_iff.mpr hb'
    have need := (Return.large_iff (φ := φ) full he h.nonneg ht).mp hf.2
    rw [replay,ite_eq_left hf,trial_eq full ha hy he h hx ht proper sp.nonneg sp.le
      (sp.input_le_exit sub) need Q o]
    rfl
  · next hf =>
    split
    · next hb =>
      intro b' hb' Q o base
      obtain rfl : b = b' := Bool.eq_iff_iff.mpr hb'
      have need := (Return.large_iff (φ := rev (x-φ)) full he h.nonneg (reverse_block ht)).mp hb.2
      have sr := sp.reversed hx
      rw [replay,ite_eq_right hf,ite_eq_left hb,trial_eq full ha hy he
        (reverse_system h hx) (rev_feasible hx) (reverse_block ht) proper sr.nonneg sr.le
        (sr.input_le_exit sub) need Q (!o)]
      rfl
    · next hb =>
      intro b' hb' Q o base
      obtain rfl : b = b' := Bool.eq_iff_iff.mpr hb'
      rw [replay,ite_eq_right hf,ite_eq_right hb]
      rfl

theorem faithful_run (full : ∀ i, i ∈ L) (ha : Reach.Active As.toFinset Y)
    (hy : ∀ U, ReturnTime.raw book (Machine.pack (vertex m) U.val) = Y U)
    (he : edge = ATSP.Path.toll Y)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (hs : S.Nonempty) :
    AllSaved (faithful L full x edge As book Y)
      (Return.Schedule.run ha (BoxLP.correct BoxLP.standard) h hx full
        (Return.shortRule full ha he (BoxLP.correct BoxLP.standard) h hx none) hs) :=
  Return.Schedule.saved_of_run ha (BoxLP.correct BoxLP.standard) h hx full _ _
    (rule_faithful full ha hy he h hx) hs

end ATSP.Runtime.OptionTape.ShortPick
