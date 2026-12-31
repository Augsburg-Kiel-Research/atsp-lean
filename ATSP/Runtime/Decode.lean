/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Layers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The secondary optimum produces a laminar price system -/

@[expose] public section
namespace ATSP.Prices.Compact
open Matrix Finset Network.Portions

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
    {b : V → ℚ} {c x : Amount V} {z : Col B → ℚ}

variable {p : Point V}

theorem crossing (h : Fits B b c x p) (e : V × V) :
    (∑ S : Shore B, prices p B S * enters S.val e) ≤ ∑ t, p.cross t e := by
  rw [charge_layers h (fun S => enters S e)]
  refine sum_le_sum fun t _ => ?_
  rcases le_total (p.height t e.1) (p.height t e.2) with le|le
  · refine le_trans ?_ (h.up t e)
    rw [← levels_eval h t e.1,← levels_eval h t e.2,← sum_sub_distrib]
    refine le_of_eq (sum_congr rfl fun d _ => ?_)
    by_cases h₁ : d ≤ p.height t e.1
    · simp [layer,enters,h₁,h₁.trans le]
    · simp [layer,enters,h₁]
  · refine le_trans (le_of_eq (sum_eq_zero fun d _ => ?_)) (h.pos _ _)
    have h₀ : ¬ (e.2 ∈ layer p t d ∧ e.1 ∉ layer p t d) :=
      fun hh => hh.2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh.1).2.trans le⟩)
    simp [enters,h₀]

theorem penalty_le (h : Fits B b c x p) : penalty (prices p B) ≤ fee p := by
  rw [separate,fee]
  simp only [at_vertex h]
  exact add_le_add le_rfl (sum_le_sum fun e _ => crossing h e)

theorem prices_nn (p : Point V) (S : Shore B) : 0 ≤ prices p B S := by
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem decoded (h : Fits B b c x p) : Supports b c x (decode p B) := by
  constructor
  · exact prices_nn p
  · intro e he
    exact (add_le_add (crossing h e) le_rfl).trans (h.arc e he)
  · rw [eval_value]
    change c ⬝ᵥ x ≤ (∑ S, prices p B S) + ∑ v, b v * p.π v
    rw [total h]
    exact h.opt

def Best (B : Finset V) (b : V → ℚ) (c x : Amount V) (p : Point V) :=
  Fits B b c x p ∧ ∀ q, Fits B b c x q → fee p ≤ fee q

theorem Best.stable (h : Best B b c x p) : Stable b c x (decode p B) := by
  refine ⟨decoded h.1,fun z hz => ?_⟩
  rw [reward_eq,reward_eq,neg_le_neg_iff]
  exact (penalty_le h.1).trans ((h.2 _ (pack_fits hz)).trans_eq (packed_fee z))

theorem Best.system (h : Best B b c x p) (hx : Feasible B b x) :
    System b c x (prices p B) p.π := by
  have hs := h.stable
  obtain ⟨hv,ht,hc⟩ := hs.1.exact hx
  rw [eval_value] at hv
  exact ⟨prices_nn p,ht,fun _ _ => hs.laminar,fun _ => hs.strong,hc,hv⟩

end ATSP.Prices.Compact
