/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Real.Transfer
public import ATSP.Joint
public import ATSP.Runtime.FiniteTour
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The tour and joint path bounds against real LP solutions -/

@[expose] public section
namespace ATSP.RealLP
open Cslib.Algorithms.Lean.TSP

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {ε : ℚ}

theorem coefficient_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ Cover.coefficient n := by
  refine le_min (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
  apply (div_le_iff₀ (by linarith : 0 < (n : ℚ))).mpr
  linarith

theorem tour_transfer {c : DirectedMetric V} {r : V} {ys : List V} {α : ℚ}
    (h : Cover.Guarantee c r ys α) (ha : 0 ≤ α) (x : V × V → ℝ) (hx : TourFeasible x) :
    ((walkCost c.cost r ys r : ℚ) : ℝ) ≤ (α : ℝ) * price c x := by
  obtain ⟨z,hz,hp⟩ := hx.rational c r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (Rat.cast_nonneg.mpr ha))
  rw [← Rat.cast_mul]
  exact Rat.cast_le.mpr (h.2 z hz)

theorem tour_bound (c : DirectedMetric V) (r : V) :
    ∃ ys, Hamiltonian r r ys ∧ ∀ x, TourFeasible x →
      ((walkCost c.cost r ys r : ℚ) : ℝ) ≤ 5.664071 * price c x := by
  obtain ⟨ys,h⟩ := ATSP.tour_bound c r
  refine ⟨ys,h.1,fun x hx => ?_⟩
  have h' := tour_transfer h (by norm_num) x hx
  norm_num at h' ⊢
  exact h'

theorem finite_tour_bound (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V) :
    ∃ ys, Hamiltonian r r ys ∧ ∀ x, TourFeasible x →
      ((walkCost c.cost r ys r : ℚ) : ℝ) ≤ (Cover.coefficient (Fintype.card V) : ℝ) * price c x := by
  obtain ⟨ys,h⟩ := ATSP.finite_tour_bound c r hn
  exact ⟨ys,h.1,tour_transfer h (coefficient_nonneg hn)⟩

theorem finite_tour_spec {n : ℕ} (c : DirectedMetric (Fin n)) (r : Fin n) (hn : 2 ≤ n) :
    ∀ x, TourFeasible x →
      ((walkCost c.cost r (Runtime.finiteTour c r) r : ℚ) : ℝ) ≤
        (Cover.coefficient n : ℝ) * price c x :=
  tour_transfer (Runtime.finiteTour_spec c r hn) (coefficient_nonneg hn)

theorem joint_bound (c : DirectedMetric V) (hs : s ≠ t) (he : 0 < ε) :
    ∃ ys, Reduction.Guarantee c s t (5664071/1000000 + ε) ys ∧
      ∀ x, PathFeasible s t x → ((walkCost c.cost s ys t : ℚ) : ℝ) ≤ 8.995130 * price c x := by
  obtain ⟨ys,hy,h⟩ := ATSP.joint_bound c hs he
  refine ⟨ys,hy,fun x hx => ?_⟩
  obtain ⟨z,hz,hp⟩ := hx.rational c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8.995130))
  have h' := (Rat.cast_le (K := ℝ)).mpr (h z hz)
  norm_num at h' ⊢
  exact h'

end ATSP.RealLP
