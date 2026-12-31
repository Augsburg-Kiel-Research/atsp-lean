/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # The common last step of the numerical proofs in Appendices C and K

The graph argument must first show that the same point would satisfy every
row. The following implication is independent of the origin of the rows.
-/

@[expose] public section
namespace ATSP.Certificate
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Minimize the weighted sum of affine rows coordinate by coordinate. -/
def boxMinimum (b : I → ℚ) (a : I → J → ℚ) (w : I → ℚ) : ℚ :=
  (∑ i, w i * b i) + ∑ j, min 0 (∑ i, w i * a i j)

/-- Positive minimum and nonnegative multipliers refute feasibility on the unit box. -/
theorem infeasible {b : I → ℚ} {a : I → J → ℚ} {w : I → ℚ}
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < boxMinimum b a w) :
    ¬ ∃ x : J → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      ∀ i, b i + ∑ j, a i j * x j ≤ 0 := by
  rintro ⟨x, hx, hr⟩
  have lower (j : J) (c : ℚ) : min 0 c ≤ c * x j := by
    rcases le_total 0 c with h | h
    · exact (min_le_left _ _).trans (mul_nonneg h (hx j).1)
    · exact (min_le_right _ _).trans (by linarith [mul_le_mul_of_nonpos_left (hx j).2 h])
  apply hpos.not_ge
  calc
    boxMinimum b a w ≤ (∑ i, w i * b i) + ∑ j, (∑ i, w i * a i j) * x j :=
      add_le_add le_rfl (sum_le_sum fun j _ => lower j _)
    _ = ∑ i, w i * (b i + ∑ j, a i j * x j) := by
      simp only [mul_add, sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [sum_comm (s := (univ : Finset J))]
    _ ≤ 0 := sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hr i)

end ATSP.Certificate
