/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnPricing
public import ATSP.Runtime.ReturnDouble
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The executable sharp path algorithm

The two ledgers use a common primal-dual optimum. Each is rounded
and shortcut separately. The cheaper resulting path is returned.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network Deletion
open ATSP.Prices.Compact (Point)

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {vs : List V} {π : V → ℚ} {c : DirectedMetric V}

def paidScaled (full : ∀ i, i ∈ vs) (T : Path.Table x (Compact.prices p {s,t}))
    (P : ReturnPlan hx R) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π)
    {d : Metrics x} (hd : Internal (Compact.prices p {s,t}) d) :
    Paid full T P 2.00391259 3.807 := by
  letI : BoxLP.Order V := BoxLP.Order.ofList vs full
  have sys := marked_system hx H R
  have ha := marked_active full x R p s t
  have he := markedEdge_price x R p s t
  have feasible := subdivide_feasible hx
  let rule := shortRule (enlarged_full full) ha he (BoxLP.correct BoxLP.standard) sys feasible none
  let r := Schedule.run ha (BoxLP.correct BoxLP.standard) sys feasible (enlarged_full full) rule (seed_nonempty P)
  let F := Optimize.adjusted (BoxLP.solver BoxLP.standard) (BoxLP.correct BoxLP.standard) r.F
  have spec := Optimize.adjusted_spec (BoxLP.correct BoxLP.standard) r.F
  let saved (i) : Saved (r.f i) (F.lower i) (Local.Clear F i) :=
    (r.saved i).replace ((and_iff_right rfl).trans (spec.2.2.1 i))
      (fun hc => spec.2.2.2 i hc.2)
  have nn : 0 ≤ coefficient full T R := by
    rw [coefficient_eq]
    exact Rooted.slope_nn hx T hd H.nonneg
  have rates := short_rates F (enlarged_full full) ha he sys spec.2.1 saved nn
  refine chooseTest (localSolver full) (markedPrice_eq x R p s t) hr H rates.1 ?_
  have hu : (∑ A, markedPrice x R p s t A) - paid (markedPrice x R p s t) (seed P) =
      unpaidTotal P (Compact.prices p {s,t}) := by
    rw [markedPrice_eq]
    exact unpaid_eq hr P H
  rw [← hu]
  exact rates.2

variable [o : BoxLP.Order V]

def solve (c : DirectedMetric V) (hst : s ≠ t) : List V :=
  let a := run c hst
  a.finish (paidScaled o.full a.T a.P a.reps a.system a.hd)
    (double o.full a.T a.Q a.reps a.system)

/-- Theorem 3 for the computed path, against each feasible rational path flow. -/
theorem solve_spec (c : DirectedMetric V) (hst : s ≠ t) :
    Hamiltonian s t (solve c hst) ∧ Ratio c s t (solve c hst) :=
  let a := run c hst
  a.finish_spec (paidScaled o.full a.T a.P a.reps a.system a.hd)
    (double o.full a.T a.Q a.reps a.system)

end ATSP.Runtime.Return
