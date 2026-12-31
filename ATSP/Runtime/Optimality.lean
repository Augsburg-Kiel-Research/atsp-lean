/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactBits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # One feasibility problem describing every optimal solution

For a free primal variable x and constraints A x ≤ b, use multipliers
y ≥ 0 satisfying yᵀ A = cᵀ. A single additional inequality compares the
dual and primal values. Weak duality then gives equality. Strong duality
ensures that every maximizer extends to a feasible pair.
-/

@[expose] public section
namespace ATSP.Runtime.Optimality
open Finset Matrix
open ATSP.Runtime.Compact (Bits)

abbrev Row (I J : Type*) := I ⊕ I ⊕ J ⊕ J ⊕ Unit
abbrev Col (I J : Type*) := J ⊕ I

variable {I J : Type*}

def primal (z : Col I J → ℚ) : J → ℚ := z ∘ Sum.inl
def dual (z : Col I J → ℚ) : I → ℚ := z ∘ Sum.inr

def matrix [DecidableEq I] (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) :
    Matrix (Row I J) (Col I J) ℚ :=
  Matrix.of <| Sum.elim (fun i => Sum.elim (A i) 0) <|
  Sum.elim (fun i => Sum.elim 0 (Pi.single i (-1))) <|
  Sum.elim (fun j => Sum.elim 0 (fun i => A i j)) <|
  Sum.elim (fun j => Sum.elim 0 (fun i => -A i j)) (fun _ => Sum.elim (-c) b)

def rhs (b : I → ℚ) (c : J → ℚ) : Row I J → ℚ :=
  Sum.elim b <| Sum.elim 0 <| Sum.elim c <| Sum.elim (-c) 0

theorem size (I J : Type*) [Fintype I] [Fintype J] :
    Fintype.card (Row I J) = 2*(Fintype.card I + Fintype.card J) + 1 ∧
    Fintype.card (Col I J) = Fintype.card I + Fintype.card J := by
  simp only [Row,Col,Fintype.card_sum,Fintype.card_unit]
  omega

variable {k : ℕ} {A : Matrix I J ℚ} {b : I → ℚ} {c : J → ℚ}

theorem rhs_bits (hb : ∀ i, Bits (b i) k) (hc : ∀ j, Bits (c j) k) (r : Row I J) :
    Bits (rhs b c r) k := by
  rcases r with i|i|j|j|u
  · exact hb i
  · exact Bits.zero _
  · exact hc j
  · exact (hc j).neg
  · exact Bits.zero _

theorem matrix_bits [DecidableEq I] (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) (hc : ∀ j, Bits (c j) k) (r : Row I J) (e : Col I J) :
    Bits (matrix A b c r e) k := by
  rcases r with i|i|j|j|u <;> rcases e with v|v
  · exact ha i v
  · exact Bits.zero _
  · exact Bits.zero _
  · change Bits ((Pi.single i (-1) : I → ℚ) v) k
    rw [Pi.single_apply]
    exact Bits.ite (Bits.one.neg.mono (Nat.zero_le _)) (Bits.zero _)
  · exact Bits.zero _
  · exact ha v j
  · exact Bits.zero _
  · exact (ha v j).neg
  · exact (hc v).neg
  · exact hb v

variable [Fintype I] [Fintype J]

def Optimal (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (x : J → ℚ) : Prop :=
  A *ᵥ x ≤ b ∧ ∀ u, A *ᵥ u ≤ b → c ⬝ᵥ u ≤ c ⬝ᵥ x

theorem dual_extension {x : J → ℚ} (h : Optimal A b c x) :
    ∃ y, 0 ≤ y ∧ y ᵥ* A = c ∧ y ⬝ᵥ b = c ⬝ᵥ x := by
  have above : BddAbove ((c ⬝ᵥ ·) '' {v | A *ᵥ v ≤ b}) :=
    ⟨c ⬝ᵥ x,Set.forall_mem_image.mpr fun u hu => h.2 u hu⟩
  obtain ⟨u,y,hu,hy,eq,cost⟩ := Matrix.exists_dual_eq_of_bddAbove A b c ⟨x,h.1⟩ above
  exact ⟨y,hy,eq,le_antisymm (cost.trans_le (h.2 u hu))
    (Matrix.dotProduct_le_dotProduct_of_mulVec_le h.1 hy eq)⟩

theorem pair_dot (a : J → ℚ) (d : I → ℚ) (z : Col I J → ℚ) :
    Sum.elim a d ⬝ᵥ z = a ⬝ᵥ primal z + d ⬝ᵥ dual z := by
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    primal,dual,Function.comp_apply]

variable [DecidableEq I]

def values (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (z : Col I J → ℚ) :
    Row I J → ℚ :=
  Sum.elim (A *ᵥ primal z) <| Sum.elim (-dual z) <|
  Sum.elim (dual z ᵥ* A) <| Sum.elim (-(dual z ᵥ* A))
    (fun _ => dual z ⬝ᵥ b - c ⬝ᵥ primal z)

theorem eval_matrix (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (z : Col I J → ℚ) :
    matrix A b c *ᵥ z = values A b c z := by
  funext r
  rcases r with i|i|j|j|u <;>
    simp only [matrix,mulVec,of_apply,Sum.elim_inl,Sum.elim_inr,values,pair_dot,
      zero_dotProduct,add_zero,zero_add,single_dotProduct,neg_one_mul,Pi.neg_apply]
  · change (fun i => A i j) ⬝ᵥ dual z = dual z ⬝ᵥ (fun i => A i j)
    exact dotProduct_comm _ _
  · change (-(fun i => A i j)) ⬝ᵥ dual z = -(dual z ⬝ᵥ fun i => A i j)
    rw [neg_dotProduct,dotProduct_comm]
  · rw [neg_dotProduct,add_comm,sub_eq_add_neg,dotProduct_comm b]

theorem feasible (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (z : Col I J → ℚ) :
    matrix A b c *ᵥ z ≤ rhs b c ↔
      A *ᵥ primal z ≤ b ∧ 0 ≤ dual z ∧ dual z ᵥ* A = c ∧
        dual z ⬝ᵥ b = c ⬝ᵥ primal z := by
  rw [eval_matrix]
  constructor
  · intro h
    have feas : A *ᵥ primal z ≤ b := fun i => h (.inl i)
    have nn : 0 ≤ dual z := fun i =>
      neg_nonpos.mp (show -dual z i ≤ 0 from h (.inr (.inl i)))
    have eq : dual z ᵥ* A = c := by
      funext j
      exact le_antisymm (h (.inr (.inr (.inl j))))
        (neg_le_neg_iff.mp (show -(dual z ᵥ* A) j ≤ -c j from h (.inr (.inr (.inr (.inl j))))))
    have gap : dual z ⬝ᵥ b - c ⬝ᵥ primal z ≤ 0 := h (.inr (.inr (.inr (.inr ()))))
    exact ⟨feas,nn,eq,le_antisymm (sub_nonpos.mp gap)
      (Matrix.dotProduct_le_dotProduct_of_mulVec_le feas nn eq)⟩
  · rintro ⟨feas,nn,eq,gap⟩ (i|i|j|j|u)
    · exact feas i
    · exact neg_nonpos.mpr (nn i)
    · exact (congrFun eq j).le
    · exact neg_le_neg (congrFun eq j).ge
    · exact sub_nonpos.mpr gap.le

theorem projection (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (x : J → ℚ) :
    (∃ z, matrix A b c *ᵥ z ≤ rhs b c ∧ primal z = x) ↔ Optimal A b c x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hx,hy,eq,he⟩ := (feasible A b c z).mp hz
    exact ⟨hx,fun _ hu => (Matrix.dotProduct_le_dotProduct_of_mulVec_le hu hy eq).trans_eq he⟩
  · intro h
    obtain ⟨y,hy,eq,he⟩ := dual_extension h
    exact ⟨Sum.elim x y, (feasible _ _ _ _).mpr ⟨h.1,hy,eq,he⟩, rfl⟩

theorem attained (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ)
    (hp : ∃ x, A *ᵥ x ≤ b) (hb : BddAbove ((c ⬝ᵥ ·) '' {v | A *ᵥ v ≤ b})) :
    (∃ z, matrix A b c *ᵥ z ≤ rhs b c) ∧
      ∀ z, matrix A b c *ᵥ z ≤ rhs b c → Optimal A b c (primal z) := by
  obtain ⟨x,y,hx,hy,eq,he⟩ := Matrix.exists_dual_eq_of_bddAbove A b c hp hb
  exact ⟨⟨Sum.elim x y, (feasible _ _ _ _).mpr ⟨hx,hy,eq,he⟩⟩,
    fun z hz => (projection _ _ _ _).mp ⟨z,hz,rfl⟩⟩

end ATSP.Runtime.Optimality
