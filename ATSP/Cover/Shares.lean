/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Marks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four large shares and the saving of equation (23)

Let m be the smallest of four top shares. Every unmarked share is at most m.
After charging the common m, an excess on the marked vertices is worth at least
0.585 per unit. Since 14 times 0.585 exceeds 7.755, this suffices for the
finite-size saving. This is equivalent to the prefix-sum argument in Appendix E.
-/

@[expose] public section
namespace ATSP.Cover.Marks
open Finset

variable {V : Type*}

theorem Distinct.map {i j k l : I} (h : Distinct i j k l)
    {f : I → V} (hf : Function.Injective f) :
    f i ≠ f j ∧ f i ≠ f k ∧ f i ≠ f l ∧ f j ≠ f k ∧ f j ≠ f l ∧ f k ≠ f l :=
  ⟨hf.ne h.1, hf.ne h.2.1, hf.ne h.2.2.1, hf.ne h.2.2.2.1,
    hf.ne h.2.2.2.2.1, hf.ne h.2.2.2.2.2⟩

/-- Four distinct large shares. The first is a maximum, b is their minimum. -/
structure Top (p : V → ℚ) (m : I → V) (b : ℚ) : Prop where
  inj : Function.Injective m
  largest : ∀ i, p (m i) ≤ p (m 0)
  bottom : ∀ i, b ≤ p (m i)
  nonnegative : (∀ v, 0 ≤ p v) → 0 ≤ b
  rest : ∀ v, (∀ i, v ≠ m i) → p v ≤ b

variable [Fintype V] [DecidableEq V]

theorem exists_top (p : V → ℚ) (hn : 4 ≤ Fintype.card V) :
    ∃ m b, Top p m b := by
  obtain ⟨a,ha,ma⟩ := exists_max_image univ p (card_pos.mp (by rw [card_univ]; omega))
  let S := univ.erase a
  have hs : S.card = Fintype.card V - 1 := card_erase_of_mem ha
  obtain ⟨b,hb,mb⟩ := exists_max_image S p (card_pos.mp (by omega))
  let T := S.erase b
  have ht : T.card = S.card - 1 := card_erase_of_mem hb
  obtain ⟨c,hc,mc⟩ := exists_max_image T p (card_pos.mp (by omega))
  let D := T.erase c
  have hd : D.card = T.card - 1 := card_erase_of_mem hc
  obtain ⟨d,hD,md⟩ := exists_max_image D p (card_pos.mp (by omega))
  have hdt := (mem_erase.mp hD).2
  have hds := (mem_erase.mp hdt).2
  let f : I → V := ![a,b,c,d]
  refine ⟨f, p d, ?_, ?_, ?_, fun h => h d, ?_⟩
  · have hba := (mem_erase.mp hb).1
    have hcb := (mem_erase.mp hc).1
    have hca := (mem_erase.mp (mem_erase.mp hc).2).1
    have hdc := (mem_erase.mp hD).1
    have hdb := (mem_erase.mp hdt).1
    have hda := (mem_erase.mp hds).1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  · exact fun i => ma _ (mem_univ _)
  · intro i
    fin_cases i
    · exact ma d (mem_univ d)
    · exact mb d hds
    · exact mc d hdt
    · exact le_rfl
  · intro v hv
    exact md v (mem_erase.mpr ⟨hv 2, mem_erase.mpr ⟨hv 1, mem_erase.mpr ⟨hv 0, mem_univ _⟩⟩⟩)

theorem Top.bound {p : V → ℚ} {m : I → V} {b : ℚ} (h : Top p m b)
    {i j k l : I} (hd : Distinct i j k l) :
    ∑ v, p v ≤ p (m i) + p (m j) + p (m k) + p (m l) +
      ((Fintype.card V : ℚ) - 4) * b := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd.map h.inj
  let M : Finset V := {m i, m j, m k, m l}
  have sz : M.card = 4 := by simp [M, hij,hik,hil,hjk,hjl,hkl]
  have sumM : ∑ v ∈ M, p v = p (m i) + p (m j) + p (m k) + p (m l) := by
    simp [M, hij,hik,hil,hjk,hjl,hkl, add_assoc]
  have outside : ∑ v ∈ univ \ M, p v ≤ ∑ _v ∈ univ \ M, b := by
    apply sum_le_sum
    intro v hv
    apply h.rest v
    intro t he
    apply (mem_sdiff.mp hv).2
    rw [he]
    rcases hd.cases t with rfl | rfl | rfl | rfl <;> simp [M]
  have le : 4 ≤ Fintype.card V := sz ▸ card_le_univ M
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ,
    sz, Nat.cast_sub le, Nat.cast_ofNat] at outside
  rw [← sum_sdiff (subset_univ M), sumM, add_comm]
  exact add_le_add_right outside _

def saving (n : ℕ) (P : ℚ) : ℚ := (7755 / 1000) / n * P

private theorem floor_bound {n : ℕ} (hn : 14 ≤ n) {P a b c d t : ℚ}
    (ht : P ≤ a + b + c + d + ((n : ℚ) - 4) * t)
    (ha : t ≤ a) (hb : t ≤ b) (hc : t ≤ c) (hd : t ≤ d) :
    saving n P ≤ 7755 / 1000 * t + 585 / 1000 * (a + b + c + d - 4*t) := by
  have hn' : 14 ≤ (n : ℚ) := by exact_mod_cast hn
  have hmul := mul_nonneg (show 0 ≤ (585 / 1000 : ℚ) * n - 7755 / 1000 by linarith)
    (show 0 ≤ a + b + c + d - 4*t by linarith)
  rw [saving, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < (n : ℚ))]
  linarith only [hmul, ht]

theorem Top.pair {p : V → ℚ} {m : I → V} {b : ℚ} (h : Top p m b)
    (hn : 14 ≤ Fintype.card V) (hnn : 0 ≤ b) {i j k l : I} (hd : Distinct i j k l) :
    saving (Fintype.card V) (∑ v, p v) ≤
      1585 / 1000 * (p (m i) + p (m j) + p (m k) + p (m l)) + p (m i) + p (m j) := by
  refine (floor_bound hn (h.bound hd) (h.bottom i) (h.bottom j) (h.bottom k) (h.bottom l)).trans ?_
  linarith only [h.bottom i, h.bottom j, h.bottom k, h.bottom l, hnn]

theorem Top.triple {p : V → ℚ} {m : I → V} {b : ℚ} (h : Top p m b)
    (hn : 14 ≤ Fintype.card V) (hnn : 0 ≤ b) {i j k l : I} (hd : Distinct i j k l)
    {S : Finset V} (hs : m 0 ∈ S) :
    saving (Fintype.card V) (∑ v, p v) ≤
      2585 / 1000 * (p (m i) + p (m j) + p (m k)) +
        585 / 1000 * (if m l ∈ S then p (m l) else 0) := by
  refine (floor_bound hn (h.bound hd) (h.bottom i) (h.bottom j) (h.bottom k) (h.bottom l)).trans ?_
  have hi := h.bottom i
  have hj := h.bottom j
  have hk := h.bottom k
  split
  · linarith
  · next hl =>
    have hle : p (m l) + 2*b ≤ p (m i) + p (m j) + p (m k) := by
      have hmax := h.largest l
      rcases hd.cases 0 with he | he | he | he
      · rw [he] at hmax; linarith
      · rw [he] at hmax; linarith
      · rw [he] at hmax; linarith
      · exact (hl (he ▸ hs)).elim
    linarith

end ATSP.Cover.Marks
