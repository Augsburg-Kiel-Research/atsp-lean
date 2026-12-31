/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact tests for eliminating individual prices in Appendix C.1 -/

@[expose] public section
namespace ATSP.Certificate.Tour

/-- A quadratic must have nonnegative endpoint values. A convex quadratic
with an interior critical point also needs a nonpositive discriminant. -/
def segmentTest (a b c l r : ℚ) : Prop :=
  0 ≤ a*l^2 + b*l + c ∧ 0 ≤ a*r^2 + b*r + c ∧
  (0 < a → 2*a*l < -b → -b < 2*a*r → b^2 ≤ 4*a*c)

instance (a b c l r : ℚ) : Decidable (segmentTest a b c l r) := by
  unfold segmentTest
  infer_instance

theorem segmentTest.nonneg {a b c l r x : ℚ} (h : segmentTest a b c l r)
    (hl : l ≤ x) (hr : x ≤ r) : 0 ≤ a*x^2 + b*x + c := by
  rcases h with ⟨hlv, hrv, hd⟩
  by_cases up : 0 ≤ a*(x+l)+b
  · nlinarith only [hlv, mul_nonneg (sub_nonneg.mpr hl) up]
  by_cases down : a*(x+r)+b ≤ 0
  · nlinarith only [hrv, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr) down]
  have ha : 0 < a := by
    by_contra! h
    nlinarith only [up, down, mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (hl.trans hr))]
  have hl' : 2*a*l < -b := by nlinarith only [up, mul_le_mul_of_nonneg_left hl ha.le]
  have hr' : -b < 2*a*r := by nlinarith only [down, mul_le_mul_of_nonneg_left hr ha.le]
  apply nonneg_of_mul_nonneg_right _ ha
  nlinarith only [hd ha hl' hr', sq_nonneg (2*a*x+b)]

/-- Check only the two extremal choices of p at each q in the price triangle. -/
theorem affine_triangle_nonneg {u v : ℚ → ℚ}
    (h₀ : ∀ q, 0 ≤ q → q ≤ 1 → 0 ≤ v q)
    (h₁ : ∀ q, 0 ≤ q → q ≤ 1 → 0 ≤ u q * (1-q) + v q)
    {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q ≤ 1) :
    0 ≤ u q * p + v q := by
  have hq' : q ≤ 1 := by linarith
  rcases le_total 0 (u q) with h | h
  · exact add_nonneg (mul_nonneg h hp) (h₀ q hq hq')
  · exact (h₁ q hq hq').trans
      (add_le_add_left (mul_le_mul_of_nonpos_left (by linarith : p ≤ 1-q) h) _)

end ATSP.Certificate.Tour
