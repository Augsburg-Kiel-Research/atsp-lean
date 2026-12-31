/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Shares
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Accounting for a single price in the enlarged seed (Appendix E)

An interval path entering a shore pays exactly once. A path starting inside
the shore pays nothing. Admissibility is needed only for a singleton price,
where the path opposite its vertex cannot collect that price.
-/

@[expose] public section
namespace ATSP.Cover.Marks

open Finset
variable {V : Type*} [DecidableEq V]

def part (R : Finset V) (y : ℚ) (v : V) : ℚ := if v ∈ R then y / R.card else 0

def met (R : Finset V) (y : ℚ) (S : Finset V) : ℚ := if Disjoint R S then 0 else y

def toll (R : Finset V) (y : ℚ) (u : V) (X : Finset V) : ℚ :=
  if u ∈ R then 0 else met R y X

variable {R : Finset V} {y : ℚ}

theorem part_nonneg (hy : 0 ≤ y) (R : Finset V) (v : V) : 0 ≤ part R y v := by
  unfold part
  split
  · exact div_nonneg hy (Nat.cast_nonneg _)
  · exact le_rfl

theorem part_sum [Fintype V] (hR : R.Nonempty) (y : ℚ) : ∑ v, part R y v = y := by
  have hn : (0 : ℚ) < R.card := Nat.cast_pos.mpr (card_pos.mpr hR)
  simp only [part, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hn.ne'

private theorem four_parts [Fintype V] (hR : R.Nonempty) (hy : 0 ≤ y)
    {m : I → V} (hm : Function.Injective m) {i j k l : I} (hd : Distinct i j k l) :
    part R y (m i) + part R y (m j) + part R y (m k) + part R y (m l) ≤ y := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd.map hm
  let M : Finset V := {m i, m j, m k, m l}
  have sumM : ∑ v ∈ M, part R y v =
      part R y (m i) + part R y (m j) + part R y (m k) + part R y (m l) := by
    simp [M, hij,hik,hil,hjk,hjl,hkl, add_assoc]
  rw [← sumM]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ M)
    (fun v _ _ => part_nonneg hy R v)).trans (part_sum hR y).le

private theorem toll_le (R : Finset V) (hy : 0 ≤ y) (u : V) (X : Finset V) :
    toll R y u X ≤ y := by
  unfold toll met
  split_ifs <;> first | exact hy | exact le_rfl

private theorem toll_plus (R : Finset V) (hy : 0 ≤ y) (u : V) (X : Finset V) :
    toll R y u X + part R y u ≤ y := by
  by_cases hu : u ∈ R
  · have hn : (1 : ℚ) ≤ R.card := by
      exact_mod_cast (show 1 ≤ R.card from card_pos.mpr ⟨u,hu⟩)
    simp only [toll, part, ite_eq_left hu, zero_add]
    rw [div_le_iff₀ (by linarith : 0 < (R.card : ℚ))]
    exact le_mul_of_one_le_right hy hn
  · rw [part, ite_eq_right hu, add_zero]
    exact toll_le R hy u X

private theorem toll_twice (hy : 0 ≤ y) (hr : 2 ≤ R.card) (u : V) (X : Finset V) :
    toll R y u X + 2 * part R y u ≤ y := by
  by_cases hu : u ∈ R
  · have hn : (2 : ℚ) ≤ R.card := by exact_mod_cast hr
    simp only [toll, part, ite_eq_left hu, zero_add]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (R.card : ℚ))]
    exact (mul_le_mul_of_nonneg_right hn hy).trans_eq (mul_comm _ _)
  · rw [part, ite_eq_right hu, mul_zero, add_zero]
    exact toll_le R hy u X

private theorem no_entry {X S : Finset V} (h : Disjoint R S) (hx : X ⊆ S) (u : V) :
    toll R y u X = 0 := by
  simp [toll, met, disjoint_of_subset_right hx h]

private theorem no_part {S : Finset V} (h : Disjoint R S) {u : V} (hu : u ∈ S) :
    part R y u = 0 := by
  exact ite_eq_right (disjoint_left.mp h.symm hu)

variable [Fintype V]

theorem pair_atom (hR : R.Nonempty) (hy : 0 ≤ y)
    {m : I → V} (hm : Function.Injective m) {i j k l : I} (hd : Distinct i j k l)
    {X : Finset V} (hx : ∀ t, m t ∈ X) (Y : Finset V) :
    1585 / 1000 * (part R y (m i) + part R y (m j) + part R y (m k) + part R y (m l)) +
      part R y (m i) + part R y (m j) + (toll R y (m i) X + toll R y (m j) Y)
      ≤ 3585 / 1000 * met R y (X ∪ Y) := by
  unfold met
  split
  · next he =>
    have zero (t : I) := no_part (y := y) he (mem_union_left Y (hx t))
    simp [zero, no_entry he subset_union_left (m i), no_entry he subset_union_right (m j)]
  · linarith only [four_parts hR hy hm hd, toll_plus R hy (m i) X, toll_plus R hy (m j) Y]

private theorem tolls_three (hR : R.Nonempty) (hy : 0 ≤ y)
    {m : I → V} (hm : Function.Injective m) {i j k l : I} (hd : Distinct i j k l)
    {X Y Z : Finset V} (hx : m k ∉ X) (hy' : m i ∉ Y) (hz : m j ∉ Z) :
    2 * (part R y (m i) + part R y (m j) + part R y (m k)) +
      (toll R y (m i) X + toll R y (m j) Y + toll R y (m k) Z) ≤ 3 * y := by
  by_cases h : 2 ≤ R.card
  · linarith only [toll_twice hy h (m i) X, toll_twice hy h (m j) Y, toll_twice hy h (m k) Z]
  have hm' := four_parts hR hy hm hd
  have bound : part R y (m i) + part R y (m j) + part R y (m k) ≤ y :=
    (le_add_of_nonneg_right (part_nonneg hy _ _)).trans hm'
  have one {v : V} (hv : v ∈ R) : R = {v} := by
    ext w
    exact ⟨fun hw => mem_singleton.mpr (card_le_one.mp (by omega) w hw v hv),
      fun hw => (mem_singleton.mp hw).symm ▸ hv⟩
  by_cases hi : m i ∈ R
  · have e₁ : toll R y (m i) X = 0 := ite_eq_left hi
    have e₂ : toll R y (m j) Y = 0 := by simp [one hi, toll, met, hy']
    linarith only [bound, e₁, e₂, toll_le R hy (m k) Z]
  by_cases hj : m j ∈ R
  · have e₁ : toll R y (m j) Y = 0 := ite_eq_left hj
    have e₂ : toll R y (m k) Z = 0 := by simp [one hj, toll, met, hz]
    linarith only [bound, e₁, e₂, toll_le R hy (m i) X]
  by_cases hk : m k ∈ R
  · have e₁ : toll R y (m k) Z = 0 := ite_eq_left hk
    have e₂ : toll R y (m i) X = 0 := by simp [one hk, toll, met, hx]
    linarith only [bound, e₁, e₂, toll_le R hy (m j) Y]
  simp only [part, ite_eq_right hi, ite_eq_right hj, ite_eq_right hk]
  linarith only [toll_le R hy (m i) X, toll_le R hy (m j) Y, toll_le R hy (m k) Z]

theorem triple_atom (hR : R.Nonempty) (hy : 0 ≤ y)
    {m : I → V} (hm : Function.Injective m) {i j k l : I} (hd : Distinct i j k l)
    {X Y Z : Finset V} (hi : m i ∈ X) (hj : m j ∈ Y) (hk : m k ∈ Z)
    (hx : m k ∉ X) (hy' : m i ∉ Y) (hz : m j ∉ Z) :
    2585 / 1000 * (part R y (m i) + part R y (m j) + part R y (m k)) +
      585 / 1000 * (if m l ∈ X ∪ Y ∪ Z then part R y (m l) else 0) +
      (toll R y (m i) X + toll R y (m j) Y + toll R y (m k) Z) ≤
      3585 / 1000 * met R y (X ∪ Y ∪ Z) := by
  by_cases he : Disjoint R (X ∪ Y ∪ Z)
  · rw [met, ite_eq_left he]
    have ei := no_part (y := y) he (mem_union_left Z (mem_union_left Y hi))
    have ej := no_part (y := y) he (mem_union_left Z (mem_union_right X hj))
    have ek := no_part (y := y) he (mem_union_right (X ∪ Y) hk)
    have el : (if m l ∈ X ∪ Y ∪ Z then part R y (m l) else 0) = 0 := by
      split
      · next h => exact no_part he h
      · rfl
    have ex : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
    have ey : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
    rw [el]
    simp [ei,ej,ek,no_entry he ex (m i),no_entry he ey (m j),no_entry he subset_union_right (m k)]
  · rw [met, ite_eq_right he]
    have el : (if m l ∈ X ∪ Y ∪ Z then part R y (m l) else 0) ≤ part R y (m l) := by
      split
      · exact le_rfl
      · exact part_nonneg hy _ _
    linarith only [tolls_three hR hy hm hd hx hy' hz, four_parts hR hy hm hd, el]

end ATSP.Cover.Marks
