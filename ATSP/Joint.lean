/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Approximation
public import ATSP.Path.Sharp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A single Hamiltonian path meeting both comparisons -/

@[expose] public section
namespace ATSP
open Cslib.Algorithms.Lean.TSP
variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {ε : ℚ}

/-- The approximation guarantee of Theorem 3. -/
theorem path_bound (c : DirectedMetric V) (hs : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ x, PathFeasible s t x →
      walkCost c.cost s ys t ≤ 8995130/1000000 * price c.cost x := by
  rw [show (8995130:ℚ)/1000000 = 8.995130 by norm_num]
  exact Path.Short.theorem_three c hs

/-- Two improvement calls suffice to preserve the LP guarantee and also
obtain the optimal-path comparison for any positive rational tolerance. -/
theorem joint_bound (c : DirectedMetric V) (hs : s ≠ t) (he : 0 < ε) :
    ∃ ys, Reduction.Guarantee c s t (5664071/1000000 + ε) ys ∧
      ∀ x, PathFeasible s t x →
        walkCost c.cost s ys t ≤ 8995130/1000000 * price c.cost x := by
  obtain ⟨ys,hy,hx,h⟩ := Path.Short.improve_from_selection c hs he (fun _ => tour_select)
  rw [show (8995130:ℚ)/1000000 = 8.995130 by norm_num,
      show (5664071:ℚ)/1000000 = 5.664071 by norm_num]
  refine ⟨ys,⟨hy,fun z hz => ?_⟩,hx⟩
  obtain ⟨hm,hc⟩ := shortcut_spec c hz
  exact (h _ hm).trans (mul_le_mul_of_nonneg_left hc (by linarith))

end ATSP
