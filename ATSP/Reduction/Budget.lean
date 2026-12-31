/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The width increment is paid for by the selected crossings -/

@[expose] public section
namespace ATSP.Reduction

variable {L K : Finset ℕ} {u : ℕ → ℕ} {A b j : ℕ} {H : ℝ}

theorem credit_payment (ha : 4 ≤ A) (hb : 2 ≤ b) (hH : 0 ≤ H)
    (hfail : H < credit A b*b*L.card) (hk : L.card ≤ 2*buckets A b*K.card)
    (hu : ∀ i ∈ K, j ≤ u i ∧ u i < 2*j) :
    credit A b*(H - (↑(K.sum u):ℝ)) ≤ credit A (b+4*j)*H := by
  let d := credit A b - credit A (b+4*j)
  have hc := credit_pos A b
  have he : (K.card:ℝ)*j ≤ (↑(K.sum u):ℝ) := by
    have hh : (K.sum (fun _ => j)) ≤ K.sum u :=
      Finset.sum_le_sum (fun i hi => (hu i hi).1)
    rw [Finset.sum_const,smul_eq_mul] at hh
    exact_mod_cast hh
  have hd : d*H ≤ credit A b*K.sum u := by
    by_cases hz : 0 ≤ d
    · have h₁ : H ≤ credit A b*b*(2*buckets A b*(K.card:ℝ)) :=
        hfail.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity))
      have h₂ := mul_le_mul_of_nonneg_left h₁ hz
      have h₃ := mul_le_mul_of_nonneg_right (credit_step ha hb j)
        (by positivity : 0 ≤ credit A b*K.card)
      unfold d at *
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_left he hc.le]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hH).trans (by positivity)
  unfold d at hd
  linarith only [hd]

theorem choose_levels (ha : 4 ≤ A) (hb : 2 ≤ b) (hc : b ≤ cap A)
    (h : (↑(L.sum u):ℝ) ≤ H) (hfail : H < credit A b*b*L.card) :
    ∃ B K, 2 ≤ B ∧ B ≤ cap A ∧ K ⊆ L ∧ K.Nonempty ∧
      (∀ i ∈ K, b + 2*u i ≤ B) ∧ credit A b*(H - (↑(K.sum u):ℝ)) ≤ credit A B*H := by
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans h
  by_cases hu : ∀ i ∈ L, 0 < u i
  · have hh : (L.card:ℝ) ≤ H := by
      have hs : (L.sum (fun _ => 1)) ≤ L.sum u := Finset.sum_le_sum hu
      rw [Finset.sum_const,smul_eq_mul,mul_one] at hs
      exact le_trans (Nat.cast_le.mpr hs) h
    have hlt : b < threshold A := by
      by_contra! hge
      have h₁ := mul_le_mul_of_nonneg_right (credit_terminal ha hge hc) (Nat.cast_nonneg L.card)
      linarith only [hh,hfail,h₁]
    have hm : 0 < L.card := by
      by_contra! hle
      rw [Nat.eq_zero_of_le_zero hle,Nat.cast_zero,mul_zero] at hfail
      exact hH.not_gt hfail
    have hl : 4*L.sum u < A*b*L.card := by
      have hh := mul_le_mul_of_nonneg_right (credit_upper ha hb)
        (by positivity : 0 ≤ (b:ℝ)*L.card)
      have ht : 4*(↑(L.sum u):ℝ) < A*(b:ℝ)*L.card := by linarith only [h,hfail,hh]
      exact_mod_cast ht
    obtain ⟨j,K,hj,hs,hk,hl',ht⟩ :=
      dyadic hm hu (Nat.mul_pos (by omega) (by omega)) (cheap_levels hl)
    refine ⟨b+4*j,K,by omega,?_,hs,hk,fun i hi => ?_,
      credit_payment ha hb hH hfail hl' ht⟩
    · apply le_trans _ (Nat.mul_le_mul_left (1+4*A) hlt.le)
      rw [add_mul,one_mul,mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _
    · have := (ht i hi).2
      omega
  · push Not at hu
    obtain ⟨i,hi,hu⟩ := hu
    refine ⟨b,{i},hb,hc,Finset.singleton_subset_iff.mpr hi,Finset.singleton_nonempty _,?_,?_⟩
    · simp [Nat.eq_zero_of_le_zero hu]
    · simp [Nat.eq_zero_of_le_zero hu]

end ATSP.Reduction
