/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Prices
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-! # Rational optimization against real feasible points

Strong duality over the rationals yields an optimal certificate with
rational entries. Casting its inequalities to the reals and applying
weak duality gives a single rational optimizer for all real comparisons.
-/

@[expose] public section
namespace ATSP.RealLP
open Matrix

variable {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ)
  (b : I → ℚ) (d : J → ℚ) {u : I → ℚ}

theorem rational_optimal (hb : 0 ≤ b) (hu : 0 ≤ u) (he : u ᵥ* A = d) :
    ∃ q : I → ℚ, 0 ≤ q ∧ q ᵥ* A = d ∧ ∀ y : I → ℝ, 0 ≤ y →
      y ᵥ* (A.map (fun x => (x : ℝ))) = (fun j => (d j : ℝ)) →
      ((q ⬝ᵥ b : ℚ) : ℝ) ≤ y ⬝ᵥ (fun i => (b i : ℝ)) := by
  obtain ⟨z,q,hz,hq,eq,hval⟩ :=
    Matrix.exists_dual_eq_of_bddAbove A b d ⟨0,by rwa [mulVec_zero]⟩
      ⟨u ⬝ᵥ b,Set.forall_mem_image.mpr fun _ h =>
        dotProduct_le_dotProduct_of_mulVec_le h hu he⟩
  have hr : A.map (fun x => (x : ℝ)) *ᵥ (fun j => (z j : ℝ)) ≤ (fun i => (b i : ℝ)) := by
    intro i
    simpa only [mulVec,dotProduct,Matrix.map_apply,Rat.cast_sum,Rat.cast_mul] using
      (Rat.cast_le (K := ℝ)).mpr (hz i)
  refine ⟨q,hq,eq,fun y hy hf => ?_⟩
  rw [hval]
  simpa only [dotProduct,Rat.cast_sum,Rat.cast_mul] using
    dotProduct_le_dotProduct_of_mulVec_le hr hy hf

theorem rational_le {y : I → ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (he : u ᵥ* A = d)
    (hy : 0 ≤ y) (hf : y ᵥ* (A.map (fun x => (x : ℝ))) = fun j => (d j : ℝ)) :
    ∃ q : I → ℚ, 0 ≤ q ∧ q ᵥ* A = d ∧ ((q ⬝ᵥ b : ℚ) : ℝ) ≤ y ⬝ᵥ (fun i => (b i : ℝ)) := by
  obtain ⟨q,hq,eq,h⟩ := rational_optimal A b d hb hu he
  exact ⟨q,hq,eq,h y hy hf⟩

end ATSP.RealLP
