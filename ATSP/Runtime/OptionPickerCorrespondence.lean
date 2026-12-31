/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerRun
public import ATSP.Runtime.ReturnPricing

/-! # The exact short action found by the tape search -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
open Rank Local Prices Deletion
open Finset
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}
variable {d : ℚ} {π : V m → ℚ} {c : DirectedMetric (V m)}
    {i j : V m}

attribute [local irreducible] Return.trials Return.board

theorem select_eq (M : Local.GenericData x φ Y S T d Short.row)
    (hm : M.model = model Short.bounds M.R M.W M.G)
    (full : ∀ i, i ∈ L) (ha : Reach.Active As.toFinset Y)
    (hy : ∀ U, ReturnTime.raw book (Machine.pack (vertex m) U.val) = Y U)
    (hl : 0 < d) (hp : 27/100 < incoming φ T) (cmp : incoming φ T ≤ outgoing φ T)
    (low : outgoing φ T < 1/2) (Q : Finset ℚ) (o : Bool) :
    let a := Return.action M full ha (BoxLP.correct BoxLP.standard) hl hp cmp low
    let C := (Return.trials (BoxLP.solver BoxLP.standard) (Return.board M full ha)
      M.G.length).filterMap (Decision.certify x T)
    select M.R M.W M.G book (Decision.relevant As.toFinset S T) d φ Q o C =
      some (Decision.walk a.H,Return.specialRates As.toFinset a Q o) := by
  have hh : good (x := x) M.R M.W M.G book (Decision.relevant As.toFinset S T) d =
      Return.good M As.toFinset := by
    funext H
    unfold good Return.good
    rw [rate_eq ha hy,hm]
  have hk (H : Candidate x T) : accepted M.R M.W M.G H = Return.accepted M H := by
    funext k
    unfold accepted Return.accepted
    rw [hm]
  unfold Return.action
  extract_lets b C spec size sizeproof present H found k inst pos
  have eq : Decision.codes.find? (Return.accepted M H) = some k :=
    (Option.some_get (Return.found Decision.codes_full (Return.some_code M H))).symm
  rw [select,hh,found,Option.map_some,visit,hk,eq]
  simp only [Option.map_some,Option.getD_some]
  unfold Return.specialRates affine
  dsimp only
  rw [rate_eq ha hy,hm]

end ATSP.Runtime.OptionTape.ShortPick
