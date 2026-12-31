/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Criterion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The single-shift pivot inequalities of Appendix K

We use the square argument with only one nonzero shift at a time.
The negative shifts are the positive shifts for the other orientation.
-/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

def B : ℚ := 3807/1000
def K : ℚ := 2807/1000
def rate : ℚ := 47/50
def h : ℚ := 133/1000
def η : ℚ := 3/40

def cross (x y : ℚ) := K*(x+y) - B*x*y
def coef (z : ℚ) := 3*B/4 - 1 + B/4*(2*z-z^2)
def inc (z g : ℚ) := K - B/2*(1+z+g/2)

def Active (z g : ℚ) := 0 ≤ g ∧ 0 ≤ coef z ∧ 0 ≤ coef (-z) ∧ 0 ≤ inc z g

theorem square {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ 1) (z : ℚ) :
    coef z*x + coef (-z)*y ≤ cross x y := by
  rcases (add_nonneg hx hy).eq_or_lt with he|hp
  · have x0 : x = 0 := by linarith
    have y0 : y = 0 := by linarith
    simp [cross,x0,y0]
  apply le_of_mul_le_mul_left _ hp
  unfold coef cross K B
  linarith only [sq_nonneg (x-y-z*(x+y)),mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr hu)]

theorem shift {x y z g i : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ 1)
    (hi : i = 0 ∨ i = 1) (hg : 0 ≤ g) (hz : 0 ≤ 1+z) :
    (coef z + g*K)*x + coef (-z)*y + g*inc z g*i ≤ cross x y + g*cross x i := by
  rcases hi with rfl|rfl
  · have hh := square hx hy hu z
    unfold cross at *
    linarith only [hh]
  have hh := square hx hy hu (z+g)
  have he := mul_nonneg (mul_nonneg hg (add_nonneg hz (div_nonneg hg (by norm_num : (0:ℚ) ≤ 2)))) (sub_nonneg.mpr hu)
  unfold coef cross inc K B at *
  linarith only [hh,he]

structure Point where
  a : ℚ
  b : ℚ
  F : ℚ
  J : ℚ

namespace Point
variable (p : Point)

def flip : Point := ⟨p.b,p.a,p.J,p.F⟩
def before (x : ℚ) := p.a + x*p.F
def after (y : ℚ) := p.b + y*p.J
def test (z g ξ : ℚ) :=
  (coef z + g*K)*(1-p.a-p.F) + coef (-z)*(1-p.b-p.J) + g*inc z g*(1-p.b) ≤ (1+g)*(K+ξ)
def Tests (ξ : ℚ) := ∀ z g, Active z g → 0 ≤ 1+z → p.test z g ξ
def Rows (ξ : ℚ) := p.Tests ξ ∧ p.flip.Tests ξ

end Point
end ATSP.Path.Short
