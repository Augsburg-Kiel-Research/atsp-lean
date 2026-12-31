/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnEndpoint
public import ATSP.Runtime.ReturnOffer
public import ATSP.Runtime.ReturnBaseline
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Constructing the second paid ledger from the ordinary schedule -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Network Deletion
open ATSP.Prices.Compact (Point)

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {vs : List V} {π : V → ℚ} {c : DirectedMetric V}

def double (full : ∀ i, i ∈ vs) (T : Path.Table x (Compact.prices p {s,t}))
    (P : ReturnPlan hx R) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π) :
    Paid full T P 2 4 := by
  letI : BoxLP.Order V := BoxLP.Order.ofList vs full
  have sys := marked_system hx H R
  have ha := marked_active full x R p s t
  have he := markedEdge_price x R p s t
  let rule := ordinaryRule (enlarged_full full) ha he sys none
  let r := Schedule.run ha (BoxLP.correct BoxLP.standard) sys (subdivide_feasible hx)
    (enlarged_full full) rule (seed_nonempty P)
  have rates := double_rates (enlarged_full full) he sys.nonneg r.F (fun i => (r.saved i).down)
  refine chooseTest (localSolver full) (markedPrice_eq x R p s t) hr H rates.1 ?_
  obtain ⟨o,le⟩ := rates.2
  have hu : (∑ A, markedPrice x R p s t A) - paid (markedPrice x R p s t) (seed P) =
      unpaidTotal P (Compact.prices p {s,t}) := by
    rw [markedPrice_eq]
    exact unpaid_eq hr P H
  rw [hu] at le
  exact ⟨(2,false),by simp [Scale.tests],o,add_le_add le_rfl le⟩

end ATSP.Runtime.Return
