/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionFeesReplay
public import ATSP.Runtime.ReturnTimeOrdinary

/-! # The adjusted short path prices retain the model at each selected split -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine ATSP.Path Rank Local Prices Deletion
open Return (Saved)
open Return.Schedule (Invariant Preserved AllSaved)
open Finset
variable {m : ℕ} {S T : Finset (V m)} {x φ : Amount (V m)}
    {Y : Prices.Shore ({none} : Finset (V m)) → ℚ} {L : List (V m)}
    {edge : V m → V m → ℚ} {As : List (Finset (V m))} {book : Pricing.Ledger}
variable {g : Node x Y} {a : Prop} {π : V m → ℚ} {c : DirectedMetric (V m)}
open ShortPick BoxLP
variable {ψ : Amount (V m)} {k : ℕ} {f : Fin k → Node x Y}

theorem special_replace (A : Finset (Finset (V m)))
    (d : Short.Action x φ Y S T) (h : Boundary T φ ψ) :
    Return.specialRates A (d.replace h) = Return.specialRates A d := by
  unfold Return.specialRates
  dsimp only [Short.Action.replace,Local.GenericDecision.replace,Local.GenericData.replace]
  rw [h.enter,h.exit]

theorem atEntry_eq (G : Control f S) (i : Fin k) (v : Saved (f i) φ a)
    (eq : a ↔ Clear G i) (h : a → Boundary (f i).zone φ (G.lower i)) (Q : Finset ℚ) (o : Bool) :
    atEntry As v Q o (Return.ordinaryRates L edge G i Q o) =
      Return.shortRates G L As.toFinset edge i (v.replace eq h) Q o := by
  cases v with
  | regular => rfl
  | forward hc d => exact congrArg (fun z : Lines => z Q o) (special_replace _ d (h hc)).symm
  | backward hc d =>
    exact congrArg (fun z : Lines => z Q (!o)) (special_replace _ d ((h hc).opposed x)).symm

variable {φ₀ : Process.Flow (V m)}
    {z : Return.Schedule.Result (Saved (x := x) (Y := Y)) S φ₀ (fun _ _ => true)}

def shortFees (L : List (V m)) (As : List (Finset (V m))) (edge : V m → V m → ℚ)
    (z : Return.Schedule.Result (Saved (x := x) (Y := Y)) S φ₀ (fun _ _ => true)) :
    Fin z.n → Local.Lines :=
  let G := Optimize.adjusted (solver standard) (correct standard) z.F
  let spec := Optimize.adjusted_spec (correct standard) z.F
  fun i => Return.shortRates G L As.toFinset edge i
    ((z.saved i).replace ((and_iff_right rfl).trans (spec.2.2.1 i))
      (fun hc => spec.2.2.2 i hc.2))

attribute [local irreducible] Optimize.adjusted

theorem shortFees_eq (full : ∀ i, i ∈ L) (hz : AllSaved (faithful L full x edge As book Y) z)
    (i : Fin z.n) (Q : Finset ℚ) (o : Bool) :
    let G := Optimize.adjusted (solver standard) (correct standard) z.F
    replay L full x (z.F.lower i) edge As (z.f i).prior (z.f i).zone book Q o
      (clearFlag z.F i) (Return.ordinaryRates L edge G i Q o) = shortFees L As edge z i Q o := by
  intro G
  have hh := Optimize.adjusted_spec (correct standard) z.F
  have hb : (true = true ∧ Clear z.F i) ↔ clearFlag z.F i = true :=
    (and_iff_right rfl).trans (clearFlag_iff _ _)
  exact (hz i _ hb Q o _).trans (atEntry_eq G i (z.saved i)
    ((and_iff_right rfl).trans (hh.2.2.1 i)) (fun hc => hh.2.2.2 i hc.2) Q o)

end ATSP.Runtime.OptionTape
