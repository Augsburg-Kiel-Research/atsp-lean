/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.SubtreeLP
public import ATSP.Network.RankFlow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Independent flow tests for all nonempty subsets of one block

Every target has its own copy of the capacities. Sources outside the
block are unrestricted. A nonpositive lower bound is harmless, including
when the block is the whole vertex set.
-/

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Rank Subtree

variable {V : Type*} [Fintype V] [DecidableEq V] {T : Finset V} {w : Amount V} {b : ℚ}

def Routed (T : Finset V) (b : ℚ) (w : Amount V) : Prop :=
  ∃ f : V → Amount V, (∀ t e, 0 ≤ f t e ∧ f t e ≤ w e) ∧
    ∀ t i, i ∈ T → (if i = t then b else 0) ≤ -div (f t) i

theorem Routed.cuts (h : Routed T b w) (D : Subtree.Part T) : b ≤ incoming w D.val := by
  obtain ⟨f,cap,bal⟩ := h
  obtain ⟨t,ht⟩ := D.property.1
  have he := sum_le_sum (s := D.val) fun i hi => bal t i (D.property.2 hi)
  rw [sum_neg_distrib,sum_div] at he
  simp only [sum_ite_eq',ht,ite_true] at he
  have hn : 0 ≤ outgoing (f t) D.val :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => (cap t _).1
  have hu : incoming (f t) D.val ≤ incoming w D.val :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => (cap t _).2
  linarith

theorem routed_of_cuts (hw : ∀ e, 0 ≤ w e)
    (h : ∀ D : Subtree.Part T, b ≤ incoming w D.val) : Routed T b w := by
  let a (t i : V) := if i = t then max b 0 else 0
  have ha (t i : V) : 0 ≤ a t i := by
    unfold a
    split
    · exact le_max_right _ _
    · exact le_rfl
  have cut (t : V) (X : Finset V) (sub : X ⊆ T) :
      ∑ i ∈ X, a t i ≤ (∑ _i ∈ X, (0:ℚ)) + outgoing (rev w) X := by
    have nonneg : 0 ≤ incoming w X :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _
    rw [sum_const_zero,zero_add]
    change _ ≤ incoming w X
    by_cases ht : t ∈ X
    · simpa [a,ht] using max_le (h ⟨X,⟨t,ht⟩,sub⟩) nonneg
    · simpa [a,ht] using nonneg
  choose g hg hb using fun t =>
    route (rev w) (a t) (fun _ => 0) T (fun _ => hw _) (ha t) (fun _ => le_rfl) (cut t)
  refine ⟨fun t => rev (g t),fun t e => hg t e.swap,fun t i hi => ?_⟩
  have hd : -div (rev (g t)) i = div (g t) i := by
    unfold div rev
    rw [neg_sub]
  rw [hd]
  have u := hb t i hi
  rw [zero_add] at u
  refine le_trans ?_ u
  unfold a
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem routed_iff (hw : ∀ e, 0 ≤ w e) :
    Routed T b w ↔ ∀ D : Subtree.Part T, b ≤ incoming w D.val :=
  ⟨Routed.cuts,routed_of_cuts hw⟩

end ATSP.Runtime.Compact
