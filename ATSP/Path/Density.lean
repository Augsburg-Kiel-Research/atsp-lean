/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Average
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The short scale law of Appendix H.4

For any given finite set of thresholds the common discretization has
exact mass one and the same truncated first moments as the density.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Short
open Finset ATSP.Scale

def limit := 2 * Real.exp (3/47)

theorem limit_gt : 2 < limit := by
  have h := Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 3/47)
  rw [Real.exp_zero] at h
  unfold limit
  linarith

theorem limit_bound : (47/50 : ℝ) * limit < 200391259/100000000 := by
  have h := Real.exp_bound' (x := 3/47) (by norm_num) (by norm_num) (n := 7) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold limit
  linarith only [h]

theorem limit_lt : limit < 3 := by linarith only [limit_bound]

structure ShortLaw (T : Finset ℝ) where
  tail : Law
  dist : Density T (47/50) 2 limit tail

theorem exists_law (T : Finset ℝ) : Nonempty (ShortLaw T) := by
  obtain ⟨l,h⟩ := density T (by norm_num : (0:ℝ) < 2) limit_gt
    (by norm_num : (0:ℝ) ≤ 47/50)
  exact ⟨l,h⟩

namespace ShortLaw
variable {T : Finset ℝ} (D : ShortLaw T)

def law : Law := (2,47/50) :: D.tail

theorem inside : Block D.law 2 3 :=
  (D.dist.inside.prepend limit_gt (by norm_num)).widen le_rfl limit_lt.le

theorem residual : mass D.tail = 3/50 := by
  rw [D.dist.total,limit,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
  norm_num

theorem total : mass D.law = 1 := by
  change 47/50 * 1 + mass D.tail = 1
  rw [D.residual]
  norm_num

theorem mean : first D.law < 200391259/100000000 := by
  change 47/50 * 2 + first D.tail < _
  rw [D.dist.value]
  linarith only [limit_bound]

theorem truncated {r : ℝ} (hr : r ∈ T) (hl : 2 < r) :
    moment D.law r = 47/50 * min r limit := by
  have hm : moment D.tail r = 47/50 * (min r limit - 2) := by
    rcases le_total r limit with h|h
    · rw [min_eq_left h]; exact (D.dist.at_cut hr hl h).2
    · rw [min_eq_right h]
      exact (D.dist.inside.after h id).trans D.dist.value
  change 47/50 * (if 2 < r then 2 else 0) + moment D.tail r = _
  rw [hm,ite_eq_left hl]; ring

theorem low {e : ℝ} (he : 0 < e) (hr : 1/e ∈ T) :
    lowLoad D.law e e ≤ 47/50 := by
  rw [lowLoad_eq _ _ he]
  rcases le_or_gt (1/e) 2 with h|h
  · have hh : moment D.law (1/e) = 0 := D.inside.before h _
    rw [hh]; norm_num
  rw [D.truncated hr h,mul_left_comm]
  apply mul_le_of_le_one_right (by norm_num)
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le).trans_eq
    (mul_div_cancel₀ _ he.ne')

theorem prob_load {e : ℝ} : lowLoad D.law e e ≤ lowProb D.law e := by
  apply D.inside.avg_mono
  intro s _ _
  split
  · exact le_of_lt ‹_›
  · exact le_rfl

theorem scale_term {d e Φ Ψ : ℝ} (hd : 0 ≤ d) (hde : d ≤ e) (he : 0 < e)
    (hr : 1/e ∈ T) (hn : 0 ≤ Ψ) :
    avg D.law (fun s => if s*e < 1 then s*d*Φ - Ψ else 0) ≤
      (47/50 * d/e) * max 0 (Φ - Ψ) := by
  let ρ := lowLoad D.law e e
  have hρ : 0 ≤ ρ := by
    refine D.inside.avg_nonneg fun s hs _ => ?_
    split
    · exact mul_nonneg (by linarith) he.le
    · exact le_rfl
  have hh : (d/e)*ρ ≤ lowProb D.law e := by
    refine le_trans ?_ D.prob_load
    exact mul_le_of_le_one_left hρ ((div_le_one he).mpr hde)
  have heq : avg D.law (fun s => if s*e < 1 then s*d*Φ - Ψ else 0) =
      (d/e*Φ)*ρ - Ψ*lowProb D.law e := by
    unfold ρ lowLoad lowProb
    rw [← avg_mul,← avg_mul,← avg_sub]
    refine avg_congr fun p _ => ?_
    split
    · rw [show (d/e * Φ) * (p.1*e) = p.1*d*Φ by
        calc
          _ = (d/e*e) * p.1 * Φ := by ring
          _ = _ := by rw [div_mul_cancel₀ _ he.ne']; ring]
      ring
    · ring
  rw [heq]
  calc
    _ ≤ (d/e)*ρ*(Φ-Ψ) := by linarith only [mul_le_mul_of_nonneg_left hh hn]
    _ ≤ (d/e)*ρ*max 0 (Φ-Ψ) := mul_le_mul_of_nonneg_left (le_max_right _ _)
      (mul_nonneg (div_nonneg hd he.le) hρ)
    _ ≤ _ := by
      rw [show (47/50:ℝ)*d/e = d/e*(47/50) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (D.low he hr) (div_nonneg hd he.le)) (le_max_left _ _)

end ShortLaw
end ATSP.Path.Short
