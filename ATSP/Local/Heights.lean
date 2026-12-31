/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Ports
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Finite height summation for the interval bound

All prices are rational. Summation over the successive lower endpoints
of the intervals suffices, without any measurability assumptions.
-/

@[expose] public section
namespace ATSP.Local
open Finset Scale.Ports

variable {I J : Type*} [Fintype I] [Fintype J]

def active (a b : I → ℚ) (t : ℚ) (i : I) := a i < t ∧ t ≤ b i

instance (a b : I → ℚ) (t : ℚ) (i : I) : Decidable (active a b t i) :=
  inferInstanceAs (Decidable (a i < t ∧ t ≤ b i))

/-- Each column is an interval open at the left endpoint. -/
theorem height_sum (a b w : I → ℚ) (G : ℚ) (hn : ∀ i, 0 ≤ w i) (hab : ∀ i, a i ≤ b i)
    (cover : ∀ t, 0 < t → t ≤ G → 1 ≤ ∑ i, if active a b t i then w i else 0) :
    G ≤ ∑ i, w i * (b i - a i) := by
  classical
  let L (t : ℚ) := univ.filter (fun i => a i < t)
  let len (t : ℚ) (i : I) := min (b i) t - min (a i) t
  have step (S : Finset I) : ∀ t, t ≤ G → L t = S → t ≤ ∑ i, w i * len t i := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro t ht he
      by_cases pos : 0 < t
      swap
      · exact (le_of_not_gt pos).trans (sum_nonneg fun i _ =>
          mul_nonneg (hn i) (sub_nonneg.mpr (min_le_min_right _ (hab i))))
      have co := cover t pos ht
      have ne : S.Nonempty := by
        by_contra hn
        have no (i) : ¬ active a b t i := fun hi =>
          hn ⟨i,he ▸ (show i ∈ L t from mem_filter.mpr ⟨mem_univ _,hi.1⟩)⟩
        simp [no] at co
        linarith
      obtain ⟨k,hk,hmax⟩ := exists_max_image S a ne
      have kt : a k < t := (mem_filter.mp (he.symm ▸ hk : k ∈ L t)).2
      have sm : L (a k) ⊂ S := by
        refine ⟨fun i hi => ?_,fun h => (lt_irrefl _ (mem_filter.mp (h hk)).2)⟩
        rw [← he]
        exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2).trans kt⟩
      have old := ih _ sm (a k) (kt.le.trans ht) rfl
      have add := mul_le_mul_of_nonneg_left co (sub_nonneg.mpr kt.le)
      rw [mul_one,mul_sum] at add
      refine le_trans (by linarith only [old,add] :
        t ≤ (∑ i, w i * len (a k) i) + ∑ i, (t-a k)*(if active a b t i then w i else 0)) ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : a i < t
      swap
      · have na : ¬active a b t i := fun hh => hi hh.1
        have tai := le_of_not_gt hi
        have tbi := tai.trans (hab i)
        simp only [ite_eq_right na,mul_zero,add_zero,len,min_eq_right tbi,min_eq_right tai,
          min_eq_right (kt.le.trans tai),min_eq_right (kt.le.trans tbi),sub_self,le_refl]
      have ik : a i ≤ a k := hmax i (he ▸
        (show i ∈ L t from mem_filter.mpr ⟨mem_univ _,hi⟩))
      simp only [len,min_eq_left ik,min_eq_left hi.le]
      split
      · rename_i h
        rw [min_eq_right h.2,min_eq_right (kt.le.trans h.2)]
        exact le_of_eq (by ring)
      · rw [mul_zero,add_zero]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub (min_le_min_left _ kt.le) le_rfl) (hn i)
  apply (step _ G le_rfl rfl).trans
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hn i)
  unfold len
  rcases le_total (a i) G with h | h
  · rw [min_eq_left h]
    exact sub_le_sub (min_le_left _ _) le_rfl
  · rw [min_eq_right h,min_eq_right (h.trans (hab i)),sub_self]
    exact sub_nonneg.mpr (hab i)

/-- A top portion simultaneously maximizes every strict tail. -/
theorem top_portion {p : I → ℚ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (D : I → ℚ) {γ : ℚ} (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∃ z, Selection p γ z ∧ ∀ t,
      min γ (∑ i, if t < D i then p i else 0) ≤ ∑ i, if t < D i then z i else 0 := by
  obtain ⟨z,hz,r,_,_,_,_,he⟩ := exists_best p D hp hγ (hγ'.trans_eq hs.symm)
  refine ⟨z,hz.toSelection,fun t => ?_⟩
  rcases le_total r t with ht | ht
  · refine (min_le_right _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    by_cases h : t < D i
    · simp [he i,h,ht.trans_lt h]
    · simp [h]
  · rcases ht.eq_or_lt with h | h
    · subst t
      refine (min_le_right _ _).trans_eq (sum_congr rfl fun i _ => ?_)
      by_cases h : r < D i <;> simp [he i,h]
    refine ((min_le_left _ _).trans_eq hz.mass.symm).trans_eq (sum_congr rfl fun i _ => ?_)
    by_cases h' : t < D i
    · rw [ite_eq_left h']
    · have low := lt_of_le_of_lt (le_of_not_gt h') h
      simp [he i,h',low.not_gt,low.ne']

end ATSP.Local
