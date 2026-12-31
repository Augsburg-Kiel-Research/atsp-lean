/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Application
public import ATSP.Local.SeedScale
public import ATSP.Scaled.Refund
public import ATSP.Runtime.SeedLP
public import ATSP.Runtime.BoxRunner
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # The general seed bound of Proposition 3

The exact real coefficient is the product of the final weight and
right endpoint of the regenerated scale table. The other coefficient
is 3.585 plus 10⁻⁸. The maximizing flow is the actual output of a
rational LP call. It may be zero, even for a nonempty seed.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP
open Finset Cslib.Algorithms.Lean.TSP Scaled ATSP.Path Network Deletion
open Certificate.Tour ATSP.Runtime

variable {V : Type} [Fintype V] [DecidableEq V] [BoxLP.Order V] {B : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {s : V} {l : List V}

theorem seed_bound (r : V) (enum : BoxLP.Enumeration)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hx : TourFeasible x) (h : SupportWalk x s s l) :
    let S := (s :: l).toFinset
    ∃ u, SeedLP.run (BoxLP.solver enum) S x c = some u ∧ InternalFlow x u S ∧
      (∀ w, InternalFlow x w S → price (toll Y) w ≤ price (toll Y) u) ∧
      ∃ ys, Hamiltonian r r ys ∧
        ((walkCost c.cost r ys r : ℚ) : ℝ) ≤ (charge (toll Y) s l : ℝ) +
          Scale.meanBound Scales.rows * ((price c.cost x - price (toll Y) u : ℚ) : ℝ) +
          (Scale.allowance + Scale.eps) * ((price c.cost x - paid Y S : ℚ) : ℝ) := by
  let S := (s :: l).toFinset
  obtain ⟨u,he,hu,ho⟩ := SeedLP.solve (BoxLP.correct enum) S hx.nonneg c
  have flow : InternalFlow x u S := ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2⟩
  refine ⟨u,he,flow,?_,?_⟩
  · intro w hw
    rw [hw.toll_price sys,flow.toll_price sys]
    exact ho w ⟨hw.nonneg,hw.le,hw.balance,hw.inside⟩
  obtain ⟨σ,b,hsel,hb⟩ := Local.seed_selection (S := S) Certificate.Tour.Table.Replay.all_excluded sys hx
    ⟨s,by simp [S]⟩ (sub_nonneg.mpr (flow.price_le c))
  obtain ⟨ys,hy,hcost⟩ := refund_either r sys hx h flow hsel
  have total : ∑ R, Y R = price c.cost x := by
    simpa [Prices.value,Prices.arc_price] using sys.total
  rw [total] at hb
  rw [walk_cost sys h,add_sub_cancel_right] at hcost
  refine ⟨ys,hy,?_⟩
  rw [flow.toll_price sys,add_assoc]
  have hc := (Rat.cast_le (K := ℝ)).mpr hcost
  rw [Rat.cast_add] at hc
  exact hc.trans (add_le_add le_rfl hb)

end ATSP
