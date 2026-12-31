/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerCorrespondence

/-! # Exact reconstruction at a valid diameter and split -/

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

attribute [local irreducible] Return.action select

theorem generated_eq {A : Finset (Finset (V m))} (b : Pivot.Board x T A)
    (D : T → T → ℚ) :
    generated b.L b.shores x T b.order D =
      Return.trials (BoxLP.solver BoxLP.standard) b D := by
  have hp (v) : both b.L b.shores x b.order D v =
      Return.pairs (BoxLP.solver BoxLP.standard) b D v := by
    unfold both Return.pairs
    cases Pivot.lists (BoxLP.solver BoxLP.standard) b.L x T v.val b.shores <;> rfl
  rw [generated,funext hp]
  rfl

theorem attempt_eq (full : ∀ i, i ∈ L) (ha : Reach.Active As.toFinset Y)
    (hy : ∀ U, ReturnTime.raw book (Machine.pack (vertex m) U.val) = Y U)
    (he : edge = ATSP.Path.toll Y)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (ht : Block x Y S T)
    (proper : T ≠ univ) (hi : i ∈ T) (hj : j ∈ T) (hd : Diameter x Y T i j d)
    (hl : 0 < d) (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (cmp : incoming φ T ≤ outgoing φ T) (need : Short.Needs x φ Y T)
    (Q : Finset ℚ) (o : Bool) :
    let M := Return.model full he ht h hx proper hi hj hd hl hn hle need.2.1 cmp need.2.2
    let a := Return.action M full ha (BoxLP.correct BoxLP.standard) hl need.2.1 cmp need.2.2
    attempt L full x φ edge As S T book Q o d ⟨i,hi⟩ =
      some (Decision.walk a.H,Return.specialRates As.toFinset a Q o) := by
  intro M a
  have sm := need.2.2.le.trans_eq Short.half.symm
  have hR : checkPorts x φ T ⟨i,hi⟩ Short.row = some M.R :=
    Decision.checkPorts_eq hx hi proper hn hle need.2.1.le (cmp.trans sm)
  have hW : checkPorts (rev x) (rev φ) T ⟨i,hi⟩ Short.row = some M.W :=
    Decision.checkPorts_eq (rev_feasible hx) hi proper (fun _ => hn _) (fun _ => hle _)
      (need.2.1.le.trans cmp) sm
  have hG : checkGeometry L full T (normalized L x T edge d) = some M.G :=
    Decision.checkGeometry_eq _ _ _ _ M.G.range
  rw [attempt]
  dsimp only
  rw [hR,hW,hG]
  have hh : generated L (As.filter fun R => decide (Disjoint R S ∧ R ⊆ T)) x T
      (Decision.vertices T L.dedup) (normalized L x T edge d) =
      Return.trials (BoxLP.solver BoxLP.standard) (Return.board M full ha) M.G.length :=
    generated_eq (Return.board M full ha) M.G.length
  rw [hh]
  exact select_eq M rfl full ha hy hl need.2.1 cmp need.2.2 Q o

theorem trial_eq (full : ∀ i, i ∈ L) (ha : Reach.Active As.toFinset Y)
    (hy : ∀ U, ReturnTime.raw book (Machine.pack (vertex m) U.val) = Y U)
    (he : edge = ATSP.Path.toll Y)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (ht : Block x Y S T)
    (proper : T ≠ univ) (hn : ∀ e, 0 ≤ φ e) (hle : ∀ e, φ e ≤ x e)
    (cmp : incoming φ T ≤ outgoing φ T) (need : Short.Needs x φ Y T)
    (Q : Finset ℚ) (o : Bool) :
    let a := Return.fromBlock full ha he (BoxLP.correct BoxLP.standard) h hx ht proper
      hn hle cmp need
    trial L full x φ edge As S T book Q o =
      (Decision.walk a.H,Return.specialRates As.toFinset a Q o) := by
  unfold Return.fromBlock
  extract_lets present pair D endpoints hl M a
  have eq : Paths.farthest L x T edge = some pair := (Option.some_get present).symm
  rw [trial,eq,Option.getD_some,inspect,dite_eq_left endpoints.1]
  rw [attempt_eq full ha hy he h hx ht proper endpoints.1 endpoints.2.1 endpoints.2.2
    hl hn hle cmp need Q o]
  rfl

end ATSP.Runtime.OptionTape.ShortPick
