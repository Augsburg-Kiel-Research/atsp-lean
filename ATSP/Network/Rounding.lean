/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.HoffmanKruskalTotalUnimodularityAndGhouilaHouri
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Rounding the auxiliary circulation (Section 3)

Each column is a separate arc. Parallel wires may have different costs and bounds.
An integer point in the box need not be cheap. Split off one integral circulation
while keeping the residual average feasible, then use induction on a common
denominator. This is an existence proof for comparison with a min-cost solver.
The running time of the eventual algorithm must be polynomial in the *bit length*
of the denominator and will not use this recursion.
-/

@[expose] public section

namespace ATSP.Network
open Cslib.Matrix.TotalUnimodularity Matrix Finset

variable {m n : ℕ}

/-- A signed integral box and exact conservation, with a column per wire. -/
def Feasible (arcs : Fin n → Fin m × Fin m) (lo hi : Fin n → ℤ) (x : Fin n → ℚ) : Prop :=
  inRatBoxPolyhedron (digraphIncMatrix arcs) lo hi 0 0 x

private theorem roundAux (arcs : Fin n → Fin m × Fin m) (lo hi : Fin n → ℤ)
    (cost : Fin n → ℚ) (d : ℕ) (x : Fin n → ℚ)
    (hx : Feasible arcs lo hi x) (hd : 0 < d)
    (grid : ∀ j, ∃ a : ℤ, (d : ℚ) * x j = a) :
    ∃ z : Fin n → ℤ, Feasible arcs lo hi (fun j => (z j : ℚ)) ∧
      cost ⬝ᵥ (fun j => (z j : ℚ)) ≤ cost ⬝ᵥ x := by
  induction d generalizing x with
  | zero => exact (Nat.lt_irrefl _ hd).elim
  | succ k ih =>
    choose a ha using grid
    by_cases hk : k = 0
    · subst k
      have eq : (fun j => (a j : ℚ)) = x := by
        funext j
        simpa using (ha j).symm
      exact ⟨a, eq.symm ▸ hx, by rw [eq]⟩
    have kp : (0 : ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have ha' (j) : (a j : ℚ) = (k + 1 : ℚ) * x j := by
      simpa only [Nat.cast_succ] using (ha j).symm
    let l (j : Fin n) := max (lo j) (a j - (k : ℤ) * hi j)
    let u (j : Fin n) := min (hi j) (a j - (k : ℤ) * lo j)
    have tight : Feasible arcs l u x := by
      refine ⟨fun j => ?_, hx.2⟩
      simp only [l, u, Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, max_le_iff, le_min_iff, ha']
      have h := hx.1 j
      exact ⟨⟨h.1, by linarith [mul_le_mul_of_nonneg_left h.2 kp.le]⟩,
        ⟨h.2, by linarith [mul_le_mul_of_nonneg_left h.1 kp.le]⟩⟩
    have htu := canonical_tu_families_poincare_bipartite_interval_and_c3.1 arcs
    obtain ⟨z, hz⟩ := (hoffman_kruskal_integral_polyhedra_iff _).2.2 htu l u 0 0 ⟨x, tight⟩
    let w : Fin n → ℚ := fun j => z j
    have bounds (j : Fin n) : ((lo j : ℚ) ≤ w j ∧ (a j : ℚ) - k * (hi j : ℚ) ≤ w j) ∧
        (w j ≤ (hi j : ℚ) ∧ w j ≤ (a j : ℚ) - k * (lo j : ℚ)) := by
      simpa only [w, l, u, Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, max_le_iff, le_min_iff] using hz.1 j
    by_cases cheap : cost ⬝ᵥ w ≤ cost ⬝ᵥ x
    · exact ⟨z, ⟨fun j => ⟨(bounds j).1.1, (bounds j).2.1⟩, hz.2⟩, cheap⟩
    let y := (k : ℚ)⁻¹ • (((k : ℚ) + 1) • x - w)
    have hy (j) : (k : ℚ) * y j = (a j : ℚ) - w j := by
      simp only [y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha']
      rw [mul_inv_cancel_left₀ kp.ne']
    have residual : Feasible arcs lo hi y := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · constructor <;> apply (mul_le_mul_iff_right₀ kp).mp <;>
          linarith only [hy j, (bounds j).1.2, (bounds j).2.2]
      · let A := (digraphIncMatrix arcs).map (Int.cast : ℤ → ℚ)
        have ex : (A *ᵥ x) i = 0 := by
          simpa using le_antisymm (hx.2 i).2 (hx.2 i).1
        have ew : (A *ᵥ w) i = 0 := by
          simpa using le_antisymm (hz.2 i).2 (hz.2 i).1
        change ((0 : Fin m → ℤ) i : ℚ) ≤ (A *ᵥ y) i ∧ (A *ᵥ y) i ≤ ((0 : Fin m → ℤ) i : ℚ)
        simp [y, mulVec_smul, mulVec_sub, ex, ew]
    have gy (j) : ∃ b : ℤ, (k : ℚ) * y j = b :=
      ⟨a j - z j, by rw [hy, Int.cast_sub]⟩
    obtain ⟨q, hq, cq⟩ := ih y residual (Nat.pos_of_ne_zero hk) gy
    refine ⟨q, hq, cq.trans ?_⟩
    simp only [y, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [inv_mul_le_iff₀ kp]
    linarith

/-- Some integral circulation satisfies the same bounds and costs no more than
the given rational one. Negative charges and compulsory arcs are allowed. -/
theorem round (arcs : Fin n → Fin m × Fin m) (lo hi : Fin n → ℤ)
    (cost x : Fin n → ℚ) (hx : Feasible arcs lo hi x) :
    ∃ z : Fin n → ℤ, Feasible arcs lo hi (fun j => (z j : ℚ)) ∧
      cost ⬝ᵥ (fun j => (z j : ℚ)) ≤ cost ⬝ᵥ x := by
  let d := ∏ j, (x j).den
  refine roundAux arcs lo hi cost d x hx (prod_pos fun j _ => (x j).pos) ?_
  intro j
  have hd : (x j).den ∣ d := dvd_prod_of_mem (fun i => (x i).den) (mem_univ j)
  exact ⟨_, Rat.clearDenom_entry hd⟩

end ATSP.Network
