/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Logarithm intervals for the replacement distribution

There are just three distinct ratios. We use the first two terms of the
odd series and a geometric upper bound on the rest. The scaled enclosing
integers remain small even after adding the errors of all 279 steps.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Scales

def unit : ℕ := 10000000000
def prec : ℕ := 1000000000000000

inductive Ratio where
  | first | rest | last

def Ratio.num : Ratio → ℕ
  | .first => 10010525535
  | .rest => 10010131899
  | .last => 10013773068

def Ratio.lo : Ratio → ℕ
  | .first => 1051999953954
  | .rest => 1012676969547
  | .last => 1376359182995

def Ratio.hi : Ratio → ℕ
  | .first => 1051999953957
  | .rest => 1012676969550
  | .last => 1376359182997

noncomputable def Ratio.value (r : Ratio) : ℝ := r.num / (unit : ℝ)

theorem Ratio.one_lt (r : Ratio) : 1 < r.value := by
  cases r <;> norm_num [value, num, unit]

private theorem bound {x r a b : ℝ} (h0 : 0 ≤ x) (h1 : x < 1)
    (hr : (1+x)/(1-x) = r)
    (ha : a ≤ 2*(x+x^3/3))
    (hb : 2*(x+x^3/3+x^5/(1-x^2)) ≤ b) :
    a ≤ Real.log r ∧ Real.log r ≤ b := by
  have hl := Real.sum_range_le_log_div h0 h1 2
  have hu := Real.log_div_le_sum_range_add h0 h1 2
  rw [hr] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem Ratio.log_bounds (r : Ratio) :
    r.lo ≤ Real.log r.value * (prec:ℝ) ∧ Real.log r.value * (prec:ℝ) ≤ r.hi := by
  have pp : (0:ℝ) < prec := by norm_num [prec]
  rw [← div_le_iff₀ pp, ← le_div_iff₀ pp]
  apply bound (x := ((r.num:ℝ) - unit) / (r.num + (unit:ℝ)))
  all_goals cases r <;> norm_num [lo, hi, value, num, unit, prec]

end ATSP.Certificate.Tour.Scales
