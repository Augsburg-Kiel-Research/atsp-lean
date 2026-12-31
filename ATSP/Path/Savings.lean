/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Saving
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The global saving from the actual endpoints of the arms -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {v : V} {d : Metrics x} {L : Fin 2 → List V}
variable {K : ℚ} {hx : PathFeasible s t x} {T : Table x Y} {a b : Middle x v}

theorem Choice.diameter (h : Choice T hx d K a b) (hd : Internal Y d)
    (hn : ∀ A, 0 ≤ Y A) (hk : 1 ≤ K) :
    (K - 1) * (K * T.diameter v) ≤
      (K + 1) * reward hx Y d K b + (tails hx d v + heads hx d v) := by
  let i := (T.maximum v).choose
  exact le_trans (mul_le_mul_of_nonneg_left (T.estimate hd hn hk v i).2 (sub_nonneg.mpr hk))
    (h.estimate hd hn hk (h.table i))

/-- Lemma 17. Both the additional joined walk and the maximizing candidate
are returned as actual support walks. Here B is K + 1. -/
theorem savings (T : Table x Y) (hr : Representatives x R) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) (hd : Internal Y d) (h : Pair x Y L)
    (hk : 1 ≤ K) :
    ∃ extra chosen : ∀ v, Middle x v,
      (∀ v, Choice T hx d K (extra v) (chosen v)) ∧
      (K - 1) * max (K * ∑ v ∈ R, T.diameter v)
        (K * metPrice Y L - ∑ v ∈ R, T.diameter v) - 2 * price c.cost x ≤
        (K + 1) * ∑ v ∈ R, reward hx Y d K (chosen v) := by
  obtain ⟨extra,hc,ht⟩ := T.connectors hr hx H hd h
  choose chosen hm using fun v => T.choose hx d K (extra v)
  refine ⟨extra,chosen,hm,?_⟩
  have side := (same_side_bound hr hx H hd).2.2
  have hn := sub_nonneg.mpr hk
  by_cases le : K * metPrice Y L - ∑ v ∈ R, T.diameter v ≤ K * ∑ v ∈ R, T.diameter v
  · rw [max_eq_left le]
    have hs := sum_le_sum (s := R) fun v _ => (hm v).diameter hd H.nonneg hk
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hs
    linarith
  · rw [max_eq_right (le_of_not_ge le)]
    have hs := sum_le_sum (s := R) fun v _ => (hm v).estimate hd H.nonneg hk (hm v).joined
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum] at hs
    have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ K + 1 by linarith)
    have h₁ : K * metPrice Y L - ∑ v ∈ R, T.diameter v ≤
        (K + 1) * (∑ v ∈ R, (extra v).covers Y) - ∑ v ∈ R, (extra v).tolls Y := by
      linarith
    linarith [mul_le_mul_of_nonneg_left h₁ hn]

end ATSP.Path
