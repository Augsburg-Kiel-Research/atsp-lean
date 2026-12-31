/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! # Rational couplings with prescribed marginals -/

@[expose] public section
namespace ATSP.Path
open Finset Matrix

variable {E F : Type*} [Fintype E] [Fintype F]

/-- Joint masses for two finite sets of labels. -/
structure Coupling (p : E → ℚ) (q : F → ℚ) (r : E × F → ℚ) : Prop where
  nonneg : ∀ a, 0 ≤ r a
  row : ∀ e, ∑ f, r (e,f) = p e
  col : ∀ f, ∑ e, r (e,f) = q f

theorem Coupling.total {p : E → ℚ} {q : F → ℚ} {r : E × F → ℚ}
    (h : Coupling p q r) (hp : ∑ i, p i = 1) : ∑ a, r a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [h.row,hp]

/-- To certify a coupling of bounded expected cost, it suffices to bound
every pair of feasible systems of transportation prices. -/
theorem exists_coupling (p : E → ℚ) (q : F → ℚ) (cost : E × F → ℚ) (B : ℚ)
    (hn : ∀ a, 0 ≤ cost a)
    (bound : ∀ α : E → ℚ, ∀ β : F → ℚ, (∀ e f, α e + β f ≤ cost (e,f)) →
      (∑ e, p e * α e) + (∑ f, q f * β f) ≤ B) :
    ∃ r : E × F → ℚ, Coupling p q r ∧ ∑ a, r a * cost a ≤ B := by
  classical
  let A : Matrix (E × F) (E ⊕ F) ℚ :=
    Matrix.of fun a => Sum.elim (fun i => if a.1 = i then 1 else 0)
      (fun j => if a.2 = j then 1 else 0)
  let b : E ⊕ F → ℚ := Sum.elim p q
  have obj (z : E ⊕ F → ℚ) : b ⬝ᵥ z =
      (∑ e, p e * z (.inl e)) + ∑ f, q f * z (.inr f) := by
    simp [b,dotProduct,Fintype.sum_sum_type]
  have arc (z : E ⊕ F → ℚ) (e : E) (f : F) :
      (A *ᵥ z) (e,f) = z (.inl e) + z (.inr f) := by
    simp [A,mulVec,dotProduct,Fintype.sum_sum_type]
  have hb (z : E ⊕ F → ℚ) (h : A *ᵥ z ≤ cost) : b ⬝ᵥ z ≤ B := by
    rw [obj]
    exact bound _ _ (fun e f => (arc z e f).symm.trans_le (h _))
  obtain ⟨z,r,hz,hr,he,eq⟩ :=
    Matrix.exists_dual_eq_of_bddAbove A cost b
      ⟨0, by rw [mulVec_zero]; exact hn⟩
      ⟨B,Set.forall_mem_image.mpr fun z h => hb z h⟩
  refine ⟨r,⟨fun a => hr a,?_,?_⟩,eq.trans_le (hb z hz)⟩
  · intro e
    have h := congrFun he (.inl e)
    simp only [vecMul,dotProduct,Fintype.sum_prod_type] at h
    rw [sum_comm] at h
    simpa [A,b] using h
  · intro f
    simpa [vecMul,dotProduct,Fintype.sum_prod_type,A,b] using congrFun he (.inr f)

end ATSP.Path
