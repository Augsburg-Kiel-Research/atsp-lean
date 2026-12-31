/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoundScale
public import ATSP.Runtime.BoundCramer
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # A polynomial bit bound on an optimal point

Complementary slackness identifies the optimal face. Making the rows
in the support of a fixed optimal dual tight adds only copies of rows
with opposite signs. The coefficient bounds therefore do not depend on
the objective, even when the feasible set has lineality.
-/

@[expose] public section
namespace ATSP.Runtime.Bound
open Finset Matrix Compact

variable {I J : Type*} [Fintype I] [Fintype J] {k : ℕ}
    {A : Matrix I J ℚ} {b : I → ℚ} {c : J → ℚ}

def length (m n k : ℕ) := integerLength m n (k + k * (m*n + m))

def optLength (m n k : ℕ) := length (m+m) n k

theorem feasible (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k)
    {x : J → ℚ} (hx : A *ᵥ x ≤ b) :
    ∃ z, A *ᵥ z ≤ b ∧ Common z (length (Fintype.card I) (Fintype.card J) k) := by
  obtain ⟨M,w,hm,hw,eq⟩ := clear ha hb
  obtain ⟨z,hz,hc⟩ := integer hm hw ((eq x).mpr hx)
  exact ⟨z,(eq z).mp hz,hc⟩

def face (A : Matrix I J ℚ) (y : I → ℚ) : Matrix (I ⊕ I) J ℚ :=
  Matrix.of (Sum.elim (fun i => A i) fun i => if y i = 0 then A i else -A i)

def target (b y : I → ℚ) : I ⊕ I → ℚ :=
  Sum.elim b fun i => if y i = 0 then b i else -b i

omit [Fintype I] in
theorem on_face {x : J → ℚ} {y : I → ℚ} :
    face A y *ᵥ x ≤ target b y ↔ A *ᵥ x ≤ b ∧ ∀ i, y i = 0 ∨ (A *ᵥ x) i = b i := by
  constructor
  · intro h
    have le : A *ᵥ x ≤ b := fun i => h (.inl i)
    refine ⟨le,fun i => or_iff_not_imp_left.mpr fun hi => le_antisymm (le i) ?_⟩
    have hh : (if y i = 0 then A i else -A i) ⬝ᵥ x ≤ if y i = 0 then b i else -b i :=
      h (.inr i)
    rw [ite_eq_right hi,ite_eq_right hi,neg_dotProduct,neg_le_neg_iff] at hh
    exact hh
  · rintro ⟨le,tight⟩ (i|i)
    · exact le i
    · change (if y i = 0 then A i else -A i) ⬝ᵥ x ≤ if y i = 0 then b i else -b i
      split
      · exact le i
      · next hi =>
        rw [neg_dotProduct,neg_le_neg_iff]
        exact ((tight i).resolve_left hi).ge

theorem maximum (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k)
    (feas : ∃ x, A *ᵥ x ≤ b) (bd : BddAbove ((c ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b})) :
    ∃ z, A *ᵥ z ≤ b ∧ (∀ x, A *ᵥ x ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ z) ∧
      Common z (optLength (Fintype.card I) (Fintype.card J) k) := by
  obtain ⟨x,y,hx,hy,hyA,he⟩ := Matrix.exists_dual_eq_of_bddAbove A b c feas bd
  have tight := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le hx hy hyA).mp he.symm
  have hh (i j) : Bits (face A y i j) k := by
    rcases i with i|i
    · exact ha i j
    change Bits ((if y i = 0 then A i else -A i) j) k
    split
    · exact ha i j
    · exact (ha i j).neg
  have hw (i) : Bits (target b y i) k := by
    rcases i with i|i
    · exact hb i
    simp only [target,Sum.elim_inr]
    split
    · exact hb i
    · exact (hb i).neg
  obtain ⟨z,hz,hc⟩ := feasible hh hw (on_face.mpr ⟨hx,tight⟩)
  obtain ⟨le,eq⟩ := on_face.mp hz
  have val := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le le hy hyA).mpr eq
  rw [Fintype.card_sum] at hc
  exact ⟨z,le,fun u hu => (Matrix.dotProduct_le_dotProduct_of_mulVec_le hu hy hyA).trans_eq
    val.symm,hc⟩

end ATSP.Runtime.Bound
