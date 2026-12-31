/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Optima
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

/-! # Real flows in the primal cut relaxations

Costs and the prescribed divergences remain rational. Real arc amounts
are unrestricted above. The matrix encoding adds a surplus for each cut
and preserves the real objective for every flow with zero diagonal.
-/

@[expose] public section
noncomputable section
namespace ATSP.RealLP
open Finset Matrix

variable {V : Type*} [Fintype V]

def price (c : DirectedMetric V) (x : V × V → ℝ) : ℝ :=
  ∑ i, ∑ j, (c.cost i j : ℝ) * x (i,j)

def div (x : V × V → ℝ) (i : V) : ℝ :=
  (∑ j, x (i,j)) - ∑ j, x (j,i)

variable [DecidableEq V]

def incoming (x : V × V → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ univ \ S, x (j,i)

structure TourFeasible (x : V × V → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  diag : ∀ v, x (v,v) = 0
  balance : ∀ v, div x v = 0
  cut : ∀ S : Finset V, S.Nonempty → S ≠ univ → 1 ≤ incoming x S

structure PathFeasible (s t : V) (x : V × V → ℝ) : Prop where
  distinct : s ≠ t
  nonneg : ∀ e, 0 ≤ x e
  diag : ∀ v, x (v,v) = 0
  balance : ∀ v, div x v = (if v = s then 1 else 0) - (if v = t then 1 else 0)
  cut : ∀ S : Finset V, S.Nonempty → s ∉ S → t ∉ S → 1 ≤ incoming x S

structure Feasible (B : Finset V) (b : V → ℚ) (x : V × V → ℝ) : Prop where
  nonneg : 0 ≤ x
  balance : ∀ i, div x i = (b i : ℝ)
  cut : ∀ S : Prices.Shore B, 1 ≤ incoming x S.val

variable {x : V × V → ℝ} {s t : V} {B : Finset V} {b : V → ℚ}

theorem TourFeasible.feasible (h : TourFeasible x) (r : V) : Feasible {r} 0 x := by
  refine ⟨h.nonneg,fun i => ?_,fun S => h.cut _ S.property.1 ?_⟩
  · simp [h.balance]
  · exact fun eq => (disjoint_singleton_right.mp S.property.2) (eq.symm ▸ mem_univ r)

private theorem cast_if (P : Prop) [Decidable P] (u v : ℚ) :
    ((if P then u else v : ℚ) : ℝ) = if P then (u : ℝ) else (v : ℝ) := by
  split <;> rfl

theorem PathFeasible.feasible (h : PathFeasible s t x) :
    Feasible {s,t} (Prices.terminals s t) x := by
  refine ⟨h.nonneg,fun i => ?_,fun S => h.cut _ S.property.1 ?_ ?_⟩
  · simp [h.balance,Prices.terminals,cast_if]
  · exact fun hs => disjoint_left.mp S.property.2 hs (by simp)
  · exact fun ht => disjoint_left.mp S.property.2 ht (by simp)

theorem incoming_eq (x : V × V → ℝ) (S : Finset V) :
    (∑ e, x e * (Prices.enters S e : ℝ)) = incoming x S := by
  rw [Fintype.sum_prod_type,sum_comm]
  unfold incoming
  rw [← sum_filter_of_ne (s := univ) (p := fun j => j ∈ S) (f := fun j =>
    ∑ i, x (i,j) * (Prices.enters S (i,j) : ℝ)) (by
      intro j _ hj
      by_contra hn
      simp [Prices.enters,hn] at hj)]
  simp only [filter_mem_eq_inter,univ_inter]
  refine sum_congr rfl fun j hj => ?_
  rw [show univ \ S = univ.filter (fun i => i ∉ S) by ext; simp,sum_filter]
  simp [Prices.enters,hj,cast_if]

theorem div_eq (x : V × V → ℝ) (v : V) :
    (∑ e, x e * (Prices.incidence e v : ℝ)) = div x v := by
  simp only [Prices.incidence,Fintype.sum_prod_type,Rat.cast_sub,cast_if,Rat.cast_one,
    Rat.cast_zero,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp [div]
  rw [sum_comm]
  simp

theorem eval_in (y : Prices.Row B → ℝ) (S : Prices.Shore B) :
    (y ᵥ* (Prices.constraints B).map (fun q => (q : ℝ))) (.inl S) =
      incoming (y ∘ Sum.inl) S.val - y (.inr S) := by
  rw [← incoming_eq]
  simp [vecMul,dotProduct,Fintype.sum_sum_type,Prices.constraints,cast_if,sub_eq_add_neg]

theorem eval_div (y : Prices.Row B → ℝ) (i : V) :
    (y ᵥ* (Prices.constraints B).map (fun q => (q : ℝ))) (.inr i) =
      div (y ∘ Sum.inl) i := by
  rw [← div_eq]
  simp [vecMul,dotProduct,Fintype.sum_sum_type,Prices.constraints]

theorem Feasible.encode (h : Feasible B b x) (c : DirectedMetric V)
    (hd : ∀ i, x (i,i) = 0) :
    ∃ y : Prices.Row B → ℝ, 0 ≤ y ∧
      y ᵥ* (Prices.constraints B).map (fun q => (q : ℝ)) =
        (fun j => (Prices.objective B b j : ℝ)) ∧
      y ⬝ᵥ (fun i => (Prices.rhs B (Prices.penalized c) i : ℝ)) = price c x := by
  let y : Prices.Row B → ℝ := Sum.elim x (fun S => incoming x S.val - 1)
  refine ⟨y,?_,?_,?_⟩
  · rintro (e|S)
    · exact h.nonneg e
    · exact sub_nonneg.mpr (h.cut S)
  · funext j
    cases j with
    | inl S =>
      rw [eval_in]
      change incoming x S.val - (incoming x S.val - 1) = ((1 : ℚ) : ℝ)
      rw [sub_sub_cancel,Rat.cast_one]
    | inr i =>
      rw [eval_div]
      exact h.balance i
  · simp only [dotProduct,Fintype.sum_sum_type,Prices.rhs,y,Sum.elim_inl,Sum.elim_inr,
      Pi.zero_apply,Rat.cast_zero,mul_zero,sum_const_zero,add_zero,Fintype.sum_prod_type,price]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases he : i = j <;> simp [Prices.penalized,he,hd,mul_comm]

end ATSP.RealLP
