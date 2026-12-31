/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Split.CoverDual
import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-! # A cheap loopless cycle cover on an arbitrary subset (Lemma 9)

Clear the costs' denominators to apply the integral Hungarian theorem.
The diagonal penalty is determined solely by the subset and the metric.
A single minimum-cost permutation works for all feasible comparisons.
-/

@[expose] public section
namespace ATSP
namespace Cover
open Finset Cslib.Algorithms.Lean.MaxFlow

variable {n : ℕ}

/-- Rational assignment, with optimal prices and a permutation. -/
theorem assignment (w : Fin n × Fin n → ℚ) :
    ∃ (σ : Equiv.Perm (Fin n)) (a b : Fin n → ℚ),
      (∀ τ : Equiv.Perm (Fin n), ∑ i, w (i,σ i) ≤ ∑ i, w (i,τ i)) ∧
      (∀ i j, a i + b j ≤ w (i,j)) ∧ ∑ i, w (i,σ i) = ∑ i, a i + ∑ j, b j := by
  let d := ∏ e, (w e).den
  have hd : 0 < (d : ℚ) := Nat.cast_pos.mpr (prod_pos fun e _ => (w e).pos)
  let c (e : Fin n × Fin n) : ℤ := (w e).num * ((d / (w e).den : ℕ) : ℤ)
  have he (e) : (d : ℚ) * w e = (c e : ℚ) :=
    Rat.clearDenom_entry (dvd_prod_of_mem (fun e => (w e).den) (mem_univ e))
  obtain ⟨σ,y,z,hmin,dual,eq⟩ := exists_perm_assignment c
  refine ⟨σ,fun i => (y i : ℚ) / d,fun j => (z j : ℚ) / d,?_,?_,?_⟩
  · intro τ
    apply (mul_le_mul_iff_right₀ hd).mp
    simp only [mul_sum,he,← Int.cast_sum]
    exact_mod_cast hmin τ
  · intro i j
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [mul_add,mul_div_cancel₀ _ hd.ne',mul_div_cancel₀ _ hd.ne',he]
    exact_mod_cast dual i j
  · apply mul_left_cancel₀ hd.ne'
    simp only [mul_add,mul_sum,he,mul_div_cancel₀ _ hd.ne',← Int.cast_sum]
    exact_mod_cast eq

/-- A diagonal cost larger than the cost of the cyclic shift excludes
every fixed point, including for metrics with zero-cost arcs. -/
theorem off_diagonal (w : Fin n → Fin n → ℚ) (hw : ∀ i j, 0 ≤ w i j) (hn : 2 ≤ n) :
    ∃ (σ : Equiv.Perm (Fin n)) (a b : Fin n → ℚ), (∀ i, σ i ≠ i) ∧
      (∀ τ : Equiv.Perm (Fin n), (∀ i, τ i ≠ i) → ∑ i, w i (σ i) ≤ ∑ i, w i (τ i)) ∧
      (∀ i j, i ≠ j → a i + b j ≤ w i j) ∧ ∑ i, w i (σ i) = ∑ i, a i + ∑ j, b j := by
  let ρ := finRotate n
  let D := (∑ i, w i (ρ i)) + 1
  let W (e : Fin n × Fin n) := if e.1 = e.2 then D else w e.1 e.2
  have hnW (e : Fin n × Fin n) : 0 ≤ W e := by
    unfold W
    split
    · exact add_nonneg (sum_nonneg fun _ _ => hw _ _) zero_le_one
    · exact hw _ _
  have cost (τ : Equiv.Perm (Fin n)) (ht : ∀ i, τ i ≠ i) :
      ∑ i, W (i,τ i) = ∑ i, w i (τ i) := by
    exact sum_congr rfl fun i _ => ite_eq_right (Ne.symm (ht i))
  obtain ⟨σ,a,b,hm,hd,he⟩ := assignment W
  have hσ (i : Fin n) : σ i ≠ i := by
    intro hi
    have hc := (single_le_sum (f := fun j => W (j,σ j))
      (fun j _ => hnW _) (mem_univ i)).trans (hm ρ)
    rw [cost ρ (rotate_ne hn), hi, show W (i,i) = D from ite_eq_left rfl] at hc
    exact (not_le_of_gt (lt_add_one _)) hc
  refine ⟨σ,a,b,hσ,?_,?_,(cost σ hσ).symm.trans he⟩
  · intro τ ht
    rw [← cost σ hσ, ← cost τ ht]
    exact hm τ
  · intro i j hij
    exact (hd i j).trans (ite_eq_right hij).le

end Cover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma 9 with the quantifier over circulation comparisons inside the
conclusion. The cover also minimizes the cost among loopless covers of U. -/
theorem exists_min_cycleCover (c : DirectedMetric V) (U : Finset V) (hu : 2 ≤ U.card) :
    ∃ σ : Equiv.Perm U, (∀ i, σ i ≠ i) ∧
      (∀ τ : Equiv.Perm U, (∀ i, τ i ≠ i) →
        ∑ i : U, c.cost i (σ i) ≤ ∑ i : U, c.cost i (τ i)) ∧
      ∀ x : Amount V, TourFeasible x → ∑ i : U, c.cost i (σ i) ≤ price c.cost x := by
  let e := U.equivFin.symm
  let z (i : Fin U.card) := (e i : V)
  have hz : Function.Injective z := fun _ _ h => e.injective (Subtype.ext h)
  let w (i j : Fin U.card) := c.cost (z i) (z j)
  obtain ⟨π,a,b,hπ,hmin,dual,he⟩ := Cover.off_diagonal w (fun _ _ => c.nonneg _ _) hu
  let σ := e.permCongr π
  have ecost : ∑ i : U, c.cost i (σ i) = ∑ i, w i (π i) := by
    rw [← Equiv.sum_comp e (fun i : U => c.cost i (σ i))]
    simp only [σ,Equiv.permCongr_apply,Equiv.symm_apply_apply,w,z]
  refine ⟨σ,?_,?_,?_⟩
  · intro i h
    apply hπ (e.symm i)
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact h
  · intro τ ht
    have hτ (i : Fin U.card) : e.symm.permCongr τ i ≠ i := by
      intro h
      apply ht (e i)
      simpa only [Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply] using congrArg e h
    rw [ecost,← Equiv.sum_comp e (fun i : U => c.cost i (τ i))]
    simpa only [Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply,w,z] using
      hmin _ hτ
  · intro x hx
    rw [ecost,he]
    exact Cover.dual_bound c hx z hz hu a b dual

/-- Lemma 9 of Hexagon 2612.12539v1. -/
theorem exists_cycleCover (c : DirectedMetric V) {x : Amount V} (hx : TourFeasible x)
    (U : Finset V) (hu : 2 ≤ U.card) :
    ∃ σ : Equiv.Perm U, (∀ i, σ i ≠ i) ∧ ∑ i : U, c.cost i (σ i) ≤ price c.cost x := by
  obtain ⟨σ,hσ,_,h⟩ := exists_min_cycleCover c U hu
  exact ⟨σ,hσ,h x hx⟩

end ATSP
