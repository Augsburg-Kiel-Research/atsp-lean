/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width potential and a local budget

Rather than sum over rounds of a partition, prove the bound on each subtree.
At width b the credit times the total leaf weight must be at most the cost of
the two restricted walks. Increasing b decreases this credit. A simultaneous
cut pays for the decrease from the cost removed in that subtree.
-/

@[expose] public section
namespace ATSP.Reduction

def threshold (A : ℕ) : ℕ := 2^(2^(16*A))
def cap (A : ℕ) := (1+4*A)*threshold A
def buckets (A b : ℕ) := (A*b).log2+1
noncomputable def phi (A b : ℕ) := Real.log (1 + Real.log ((A:ℝ)*b))
noncomputable def credit (A b : ℕ) :=
  max (1/(cap A:ℝ)) ((A:ℝ)/4 - (phi A b - phi A 2)/16)

variable {A b : ℕ}

theorem threshold_le (A : ℕ) : threshold A ≤ cap A := by
  rw [cap,add_mul,one_mul]
  exact Nat.le_add_right _ _

theorem two_threshold (A : ℕ) : 2 ≤ threshold A := by
  have hh : 1 ≤ (2:ℕ)^(16*A) := Nat.one_le_pow _ _ (by decide)
  exact (show 2^1 ≤ threshold A from Nat.pow_le_pow_right (by decide) hh)

theorem cap_pos (A : ℕ) : 0 < cap A :=
  lt_of_lt_of_le (by decide : 0 < 2) ((two_threshold A).trans (threshold_le A))

theorem credit_pos (A b : ℕ) : 0 < credit A b :=
  lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr (cap_pos A))) (le_max_left _ _)

theorem log_two_lb : (1:ℝ)/2 ≤ Real.log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith

theorem log_ab (ha : 4 ≤ A) (hb : 2 ≤ b) : 0 ≤ Real.log ((A:ℝ)*b) := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ A*b from Nat.mul_pos (by omega) (by omega))

theorem phi_mono (ha : 4 ≤ A) (hb : 2 ≤ b) : phi A 2 ≤ phi A b := by
  have ht := log_ab ha (le_refl 2)
  have hp : (0:ℝ) < A := Nat.cast_pos.mpr (by omega)
  apply Real.log_le_log (by linarith only [ht])
  exact add_le_add_right (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hp.le)) _

theorem credit_upper (ha : 4 ≤ A) (hb : 2 ≤ b) : 4*credit A b ≤ A := by
  have hh : (4:ℝ) ≤ A := by exact_mod_cast ha
  have ht : (1:ℝ) ≤ cap A := by exact_mod_cast (cap_pos A : 1 ≤ cap A)
  have hf := one_div_le_one_div_of_le zero_lt_one ht
  unfold credit
  rcases max_choice (1/(cap A:ℝ)) ((A:ℝ)/4 - (phi A b - phi A 2)/16) with h|h <;>
    rw [h] <;> linarith only [hf,hh,phi_mono ha hb]

theorem initial_credit (ha : 4 ≤ A) : credit A 2 = A/4 := by
  apply le_antisymm (by linarith only [credit_upper ha (le_refl 2)])
  exact le_trans (by linarith : (A:ℝ)/4 ≤ (A:ℝ)/4 - (phi A 2 - phi A 2)/16) (le_max_right _ _)

theorem phi_large (ha : 4 ≤ A) (hb : threshold A ≤ b) : 4*A + phi A 2 ≤ phi A b := by
  have hA : (4:ℝ) ≤ A := by exact_mod_cast ha
  have ha' : 0 < A := by omega
  have hB := log_ab ha (le_refl 2)
  norm_num at hB
  have hsmall : phi A 2 ≤ 2*A := by
    have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (A:ℝ)*2)
    have hv := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+Real.log ((A:ℝ)*2))
    unfold phi
    norm_num
    linarith only [hu,hv]
  let n := 16*A-1
  have hn : n+1 = 16*A := by unfold n; omega
  have hc : (n:ℝ)+1 = 16*A := by exact_mod_cast hn
  have hl : (2:ℝ)^n ≤ 1 + Real.log ((A:ℝ)*b) := by
    have hh : (2:ℝ)^(2^(16*A) : ℕ) ≤ A*(b:ℝ) := by
      exact_mod_cast hb.trans (Nat.le_mul_of_pos_left b ha')
    have hlog := Real.log_le_log (by positivity) hh
    rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,← hn,pow_succ] at hlog
    linarith only [hlog,mul_le_mul_of_nonneg_left log_two_lb (by positivity : 0 ≤ (2:ℝ)^n)]
  have hh := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hh
  unfold phi at *
  linarith only [hh,hsmall,hc,hA,mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg n)]

theorem credit_terminal (ha : 4 ≤ A) (hb : threshold A ≤ b) (hu : b ≤ cap A) :
    credit A b * b ≤ 1 := by
  have hp : (0:ℝ) < cap A := Nat.cast_pos.mpr (cap_pos A)
  have hm : (A:ℝ)/4 - (phi A b - phi A 2)/16 ≤ 1 / cap A := by
    linarith only [phi_large ha hb,(one_div_pos.mpr hp)]
  rw [credit,max_eq_left hm,one_div,inv_mul_le_iff₀ hp,mul_one]
  exact Nat.cast_le.mpr hu

theorem log_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log y - Real.log x)*x ≤ y-x := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hh
  have hl := mul_le_mul_of_nonneg_right hh hx.le
  rwa [sub_mul (y/x) 1,div_mul_cancel₀ _ hx.ne',one_mul] at hl

theorem buckets_le (ha : 4 ≤ A) (hb : 2 ≤ b) :
    (buckets A b:ℝ) ≤ 2*(1+Real.log ((A:ℝ)*b)) := by
  have h : (2:ℝ)^(A*b).log2 ≤ A*(b:ℝ) := by
    exact_mod_cast Nat.log2_self_le (n := A*b) (by positivity)
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  rw [buckets,Nat.cast_succ]
  linarith only [hh,mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg (A*b).log2)]

theorem phi_diff (ha : 4 ≤ A) (hb : 2 ≤ b) (j : ℕ) :
    (phi A (b+4*j) - phi A b)*b*(1+Real.log ((A:ℝ)*b)) ≤ 4*j := by
  have hA : (0:ℝ) < A := Nat.cast_pos.mpr (by omega)
  have hB : (0:ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hl := log_ab ha hb
  have hr := log_ab ha (show 2 ≤ b+4*j by omega)
  have hh := log_diff (by linarith : 0 < 1+Real.log ((A:ℝ)*b))
    (by linarith : 0 < 1+Real.log ((A:ℝ)*(↑(b+4*j:ℕ))))
  have hk := log_diff (by positivity : 0 < (A:ℝ)*b)
    (by positivity : 0 < (A:ℝ)*(↑(b+4*j:ℕ)))
  unfold phi
  apply le_of_mul_le_mul_left _ hA
  have hm := mul_le_mul_of_nonneg_right hh (mul_pos hA hB).le
  push_cast at hk hm ⊢
  linarith only [hk,hm]

theorem credit_step (ha : 4 ≤ A) (hb : 2 ≤ b) (j : ℕ) :
    (credit A b - credit A (b+4*j))*(2*b*(buckets A b:ℝ)) ≤ j := by
  by_cases hh : credit A b ≤ credit A (b+4*j)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by positivity)).trans
      (Nat.cast_nonneg _)
  have hn := lt_of_not_ge hh
  have hlo : (1/(cap A:ℝ)) ≤ credit A (b+4*j) := le_max_left _ _
  have hhi : (A:ℝ)/4 - (phi A (b+4*j) - phi A 2)/16 ≤ credit A (b+4*j) :=
    le_max_right _ _
  have hmax : credit A b = (A:ℝ)/4 - (phi A b - phi A 2)/16 := by
    exact (max_choice _ _).resolve_left (hlo.trans_lt hn).ne'
  have hu : 16*(credit A b - credit A (b+4*j)) ≤ phi A (b+4*j) - phi A b := by
    linarith only [hhi,hmax]
  have hs := mul_le_mul_of_nonneg_left (buckets_le ha hb)
    (mul_nonneg (sub_nonneg.mpr hn.le) (Nat.cast_nonneg b))
  have hk := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Nat.cast_nonneg b) (add_nonneg zero_le_one (log_ab ha hb)))
  linarith only [hs,hk,phi_diff ha hb j]

end ATSP.Reduction
