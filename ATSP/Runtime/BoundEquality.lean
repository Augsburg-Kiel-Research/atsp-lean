/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoundOptimum

/-! # Small optimal points for equality form with nonnegative variables -/

@[expose] public section
namespace ATSP.Runtime.Bound
open Finset Matrix Compact

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {k : ℕ}
    {A : Matrix I J ℚ} {b : I → ℚ} {c : J → ℚ}

def stack (A : Matrix I J ℚ) : Matrix (I ⊕ I ⊕ J) J ℚ :=
  Matrix.of (Sum.elim (fun i => A i) (Sum.elim (fun i => -A i) fun j => -Pi.single j 1))

def right (b : I → ℚ) (J : Type*) : I ⊕ I ⊕ J → ℚ := Sum.elim b (Sum.elim (-b) 0)

omit [Fintype I] in
theorem stack_iff {x : J → ℚ} : stack A *ᵥ x ≤ right b J ↔ 0 ≤ x ∧ A *ᵥ x = b := by
  constructor
  · intro h
    constructor
    · intro j
      have hh : (-Pi.single j (1:ℚ)) ⬝ᵥ x ≤ 0 := h (.inr (.inr j))
      rw [neg_dotProduct,single_dotProduct,one_mul,neg_nonpos] at hh
      exact hh
    funext i
    refine le_antisymm (h (.inl i)) ?_
    have hh : (-(A i)) ⬝ᵥ x ≤ -(b i) := h (.inr (.inl i))
    rw [neg_dotProduct,neg_le_neg_iff] at hh
    exact hh
  · rintro ⟨hn,eq⟩ (i|i|j)
    · exact (congrFun eq i).le
    · change (-(A i)) ⬝ᵥ x ≤ -(b i)
      rw [neg_dotProduct]
      exact neg_le_neg (congrFun eq i).ge
    · change (-Pi.single j (1:ℚ)) ⬝ᵥ x ≤ 0
      rw [neg_dotProduct,single_dotProduct,one_mul,neg_nonpos]
      exact hn j

omit [Fintype I] [Fintype J] in
theorem stack_bits (ha : ∀ i j, Bits (A i j) k) (i j) : Bits (stack A i j) k := by
  rcases i with i|i|r
  · exact ha i j
  · exact (ha i j).neg
  · change Bits (-((Pi.single r (1:ℚ) : J → ℚ) j)) k
    rw [Pi.single_apply]
    split
    · exact Bits.one.neg.mono (Nat.zero_le _)
    · exact (Bits.zero _).neg

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem right_bits (hb : ∀ i, Bits (b i) k) (i) : Bits (right b J i) k := by
  rcases i with i|i|j
  · exact hb i
  · exact (hb i).neg
  · exact Bits.zero _

def eqLength (m n k : ℕ) := optLength (m + (m+n)) n k

theorem minimum (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k)
    (feas : ∃ x, 0 ≤ x ∧ A *ᵥ x = b) (bd : ∃ r, ∀ x, 0 ≤ x → A *ᵥ x = b → r ≤ c ⬝ᵥ x) :
    ∃ z, 0 ≤ z ∧ A *ᵥ z = b ∧ (∀ x, 0 ≤ x → A *ᵥ x = b → c ⬝ᵥ z ≤ c ⬝ᵥ x) ∧
      Common z (eqLength (Fintype.card I) (Fintype.card J) k) := by
  obtain ⟨x,hx⟩ := feas
  obtain ⟨r,hr⟩ := bd
  have above : BddAbove (((-c) ⬝ᵥ ·) '' {y | stack A *ᵥ y ≤ right b J}) := by
    refine ⟨-r,Set.forall_mem_image.mpr fun y hy => ?_⟩
    obtain ⟨hn,he⟩ := stack_iff.mp hy
    rw [neg_dotProduct]
    exact neg_le_neg (hr y hn he)
  obtain ⟨z,hz,ho,hc⟩ := maximum (stack_bits ha) (right_bits hb) ⟨x,stack_iff.mpr hx⟩ above
  obtain ⟨hn,he⟩ := stack_iff.mp hz
  simp only [Fintype.card_sum] at hc
  refine ⟨z,hn,he,fun y nn eq => ?_,hc⟩
  simpa only [neg_dotProduct,neg_le_neg_iff] using ho y (stack_iff.mpr ⟨nn,eq⟩)

end ATSP.Runtime.Bound
