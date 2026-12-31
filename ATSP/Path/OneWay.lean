/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.PortPayment
public import ATSP.Path.MedianSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The saving from one direction of backward selection (Appendix I.5) -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

/-- Saving comparison for one direction at the constants of (29). -/
def OneWay (F G P p D S : ℚ) : Prop :=
  72 / 25 * 2.807 * F - (72 / 25 - 24 / 125) * G - P + 77 / 200 * p -
      (2 * (24 / 125) + 2 * (7 / 25) / 3.807 + 77 / 200) * D ≤
    (72 / 25 + (7 / 25) / 3.807) * S

theorem one_way_arithmetic {F G P p D S X Y U J : ℚ}
    (avg : 2.807 * F - G - X ≤ Y)
    (median : 72 / 25 * Y ≤ P + 77 / 200 * (D - p) + 24 / 125 * U + 7 / 25 * J)
    (height : U ≤ 2 * D - G) (range : 3.807 * J ≤ X + 2 * D) (payment : X ≤ S) :
    OneWay F G P p D S := by
  unfold OneWay
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {F G : V → ℚ} {C : Chain hx R}

theorem Backward.one_way (B : Backward C Y d 2.807 G)
    (hr : Representatives x R) (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d F G) (hd : Internal Y d) (T : Table x Y) :
    OneWay (∑ v ∈ R, F v) (∑ v ∈ R, G v) (price c.cost x) (π t - π s)
      (∑ v ∈ R, T.diameter v) (netSaving C Y d 2.807 (B.selected T) B.y) := by
  choose a A hin using fun v => extremes (entryPorts hx v).trim.nonempty
    (enterAdj Y π : Entrances hx v → ℚ)
  choose b E hout using fun v => extremes (exitPorts hx v).trim.nonempty
    (exitAdj Y π : Exits hx v → ℚ)
  have hk : (0:ℚ) ≤ 2.807 := by norm_num
  have he := (range_bounds hr hx H T hin hout).1
  obtain ⟨U,J,_,hm,hu,hj⟩ := B.median_sum H peaks hd hk T hout
  have hs := sum_le_sum (s := univ) (fun v _ => hm v)
  simp only [sum_add_distrib,← mul_sum] at hs
  rw [sum_coe_sort R (innerCost x c),sum_coe_sort R (fun v => E v - b v)] at hs
  refine one_way_arithmetic (B.average_sum peaks hk H.nonneg) ?_ hu (J := ∑ v, J v)
    (by linarith only [hj]) (B.actual peaks T hd H.nonneg hk)
  linarith [inner_sum hr hx c]

end ATSP.Path
