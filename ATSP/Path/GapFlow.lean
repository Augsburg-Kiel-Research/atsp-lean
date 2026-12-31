/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Split.CoverDual
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

/-! # Charging independent unit flows by gaps with disjoint positive supports -/

@[expose] public section
namespace ATSP.Path
open Finset Cslib.Algorithms.Lean.MaxFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The terminals may coincide. For a transfer between equal terminals
use the zero flow. Each other transfer can use the full capacities. -/
theorem gap_bound {x : Amount V} (hx : TourFeasible x) (w : V → V → ℚ)
    (z : Fin n → V) (hn : 2 ≤ n) (g : Fin n → V → ℚ) (s : Fin n → ℚ)
    (hw : ∀ u v, 0 ≤ w u v) (step : ∀ i u v, g i v - g i u ≤ w u v)
    (hnn : ∀ i u, 0 ≤ g i u) (unique : ∀ v, ∃ i, ∀ j, j ≠ i → g j v = 0)
    (terminal : ∀ i j, i ≠ j → s i ≤ g i (z i) - g j (z i)) :
    ∑ i, s i ≤ price w x := by
  let ρ := finRotate n
  have flows (i : Fin n) : ∃ f : Amount V, (∀ e, 0 ≤ f e ∧ f e ≤ x e) ∧
      price (fun u v => g i v - g i u) f = g i (z i) - g i (z (ρ i)) := by
    by_cases h : z (ρ i) = z i
    · exact ⟨0,fun e => ⟨le_rfl,hx.nonneg e⟩,by simp [price,h]⟩
    obtain ⟨f,hf,hval⟩ := ((tourFeasible_iff_rootFlows (z (ρ i)) x).mp hx).2.2.2 _ h
    exact ⟨f,fun e => ⟨hf.1 _ _,hf.2.1 _ _⟩,Cover.potential_flow _ hf hval⟩
  choose f hf hval using flows
  have pay (u v : V) :
      ∑ i, (g i v - g i u) * f i (u,v) ≤ w u v * x (u,v) := by
    obtain ⟨k,hk⟩ := unique v
    rw [← sum_erase_add _ _ (mem_univ k)]
    refine (add_le_of_nonpos_left ?_).trans
      (mul_le_mul (step k u v) (hf k _).2 (hf k _).1 (hw u v))
    refine sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg ?_ (hf i _).1
    rw [hk i (mem_erase.mp hi).1]
    exact sub_nonpos.mpr (hnn i u)
  have rearrange : ∑ i, g (ρ.symm i) (z i) = ∑ i, g i (z (ρ i)) := by
    rw [← Equiv.sum_comp ρ (fun i => g (ρ.symm i) (z i))]
    simp
  calc
    _ ≤ ∑ i, (g i (z i) - g (ρ.symm i) (z i)) := by
      refine sum_le_sum fun i _ => terminal i _ ?_
      intro h
      exact Cover.rotate_ne hn i ((congrArg ρ h).trans (ρ.apply_symm_apply i))
    _ = ∑ i, price (fun u v => g i v - g i u) (f i) := by
      rw [sum_sub_distrib,rearrange,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => (hval i).symm
    _ ≤ price w x := by
      unfold price
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun v _ => pay u v

end ATSP.Path
