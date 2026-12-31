/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Penalty
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Grouping all dual columns with the same representative -/

@[expose] public section
namespace ATSP.Prices.Compact
open Matrix Finset Network.Portions

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
    {b : V → ℚ} {c x : Amount V} {z : Col B → ℚ}

omit [DecidableEq V] [Fintype V] in
theorem owns (S : Shore B) : owner S ∈ S.val := S.property.1.choose_spec

theorem top_eq (z : Col B → ℚ) (t : V) :
    (pack z).height t t = ∑ S : Shore B, if owner S = t then z (.inl S) else 0 := by
  refine sum_congr rfl fun S _ => ?_
  by_cases h : owner S = t
  · subst t
    simp [owns]
  simp [h]

theorem pack_fits (h : Supports b c x z) : Fits B b c x (pack z) := by
  constructor
  · intro t v
    exact sum_nonneg fun S _ => by split; exact h.nonneg _; exact le_rfl
  · intro t v
    rw [top_eq]
    refine sum_le_sum fun S _ => ?_
    by_cases ht : owner S = t
    · simp [ht]
      split
      · exact le_rfl
      · exact h.nonneg _
    simp [ht]
  · intro t v hv
    exact sum_eq_zero fun S _ => ite_eq_right fun hh => disjoint_left.mp S.property.2 hh.2 hv
  · intro t e
    refine sum_nonneg fun S _ => ?_
    split
    · exact mul_nonneg (h.nonneg _) (by unfold enters; split <;> simp)
    exact le_rfl
  · intro t e
    simp only [pack,← sum_sub_distrib]
    refine sum_le_sum fun S _ => ?_
    have hn := h.nonneg S
    by_cases ht : owner S = t <;> by_cases hu : e.1 ∈ S.val <;>
      by_cases hv : e.2 ∈ S.val <;> simp [ht,hu,hv,enters,hn]
  · intro e he
    rw [packed_cross]
    exact h.bound e he
  · have hs : ∑ t, (pack z).height t t = ∑ S : Shore B, z (.inl S) := by
      simp only [top_eq]
      rw [sum_comm]
      simp
    rw [hs]
    exact h.covers.trans_eq (eval_value _ _)

end ATSP.Prices.Compact
