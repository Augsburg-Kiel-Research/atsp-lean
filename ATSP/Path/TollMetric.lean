/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Tolls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The self-pricing toll metric

A laminar family of tight strong shores on a circulation can itself be
used as the metric for a deletion schedule. Each shore contributes a cut
pseudometric. The potential is the half-price at the vertex.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset V}
variable {Y : Shore B → ℚ} {x : Amount V}

def tollMetric (Y : Shore B → ℚ) (hn : ∀ A, 0 ≤ Y A) : DirectedMetric V where
  cost := toll Y
  nonneg := toll_nonneg hn
  diag := by intro i; simp [toll,enters]
  triangle := by
    intro i j k
    unfold toll
    rw [← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    have ht : enters A.val (i,k) + enters A.val (k,i) ≤
        enters A.val (i,j) + enters A.val (j,i) +
          (enters A.val (j,k) + enters A.val (k,j)) := by
      by_cases hi : i ∈ A.val <;> by_cases hj : j ∈ A.val <;>
        by_cases hk : k ∈ A.val <;> simp [enters,hi,hj,hk]
    linarith [mul_le_mul_of_nonneg_left ht (hn A)]

theorem toll_system (hx : TourFeasible x) (hn : ∀ A, 0 ≤ Y A)
    (ht : ∀ A, 0 < Y A → incoming x A.val = 1)
    (hl : ∀ A D, 0 < Y A → 0 < Y D →
      Disjoint A.val D.val ∨ A.val ⊆ D.val ∨ D.val ⊆ A.val)
    (hs : ∀ A, 0 < Y A → Strong x A.val) :
    System 0 (arcCost (tollMetric Y hn)) x Y (halfPrice Y) := by
  have he (e : V × V) :
      Prices.charge Y (halfPrice Y) e = arcCost (tollMetric Y hn) e := by
    obtain ⟨i,j⟩ := e
    change (∑ A, Y A * enters A.val (i,j)) + (halfPrice Y i - halfPrice Y j) =
      toll Y i j
    rw [← toll_eq]; ring
  refine ⟨hn,ht,hl,hs,fun e _ => he e,?_⟩
  have priceEq : ∀ A, Y A * incoming x A.val = Y A := by
    intro A
    rcases (hn A).eq_or_lt with hz|hp
    · simp [← hz]
    · rw [ht A hp,mul_one]
  have add (A : Shore B) : (∑ e, Y A * enters A.val e * x e) = Y A := by
    refine Eq.trans ?_ (priceEq A)
    rw [← incoming_eq, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have vanish : (∑ e, (halfPrice Y e.1 - halfPrice Y e.2) * x e) = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [sub_mul,sum_sub_distrib,← mul_sum]
    rw [sum_comm (f := fun i j => halfPrice Y j * x (i,j))]
    simp only [← mul_sum]
    exact sub_eq_zero.mpr (sum_congr rfl fun i _ =>
      congrArg (halfPrice Y i * ·) (sub_eq_zero.mp (hx.balance i)))
  rw [value,dotProduct]
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero,← he,Prices.charge,
    add_mul,sum_add_distrib,vanish,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun A _ => (add A).symm

end ATSP.Path
