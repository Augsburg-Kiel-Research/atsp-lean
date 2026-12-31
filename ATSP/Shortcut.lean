/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Basic
public import CslibFrontier.Algorithms.Lean.TSP.Walk
public import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.Group.Defs

/-! # Shortcutting with fixed endpoints and asymmetric rational costs -/

@[expose] public section
namespace ATSP
open Cslib.Algorithms.Lean.TSP

variable {V : Type*}

/-- The proof never reverses an edge. -/
theorem shortcut_cost (c : DirectedMetric V) {xs ys : List V} (h : xs.Sublist ys) (s t : V) :
    walkCost c.cost s xs t ≤ walkCost c.cost s ys t := by
  induction h generalizing s with
  | slnil => exact le_rfl
  | @cons l₁ l₂ v h ih =>
    apply le_trans _ (add_le_add_right (ih v) (c.cost s v))
    cases l₁ with
    | nil => exact c.triangle s v t
    | cons w ws =>
      simp only [walkCost, ← add_assoc]
      exact add_le_add_left (c.triangle s v w) _
  | cons_cons v _ ih =>
    exact add_le_add_right (ih v) (c.cost s v)

variable [DecidableEq V]

/-- Keep the prescribed start and end, and the last internal visit elsewhere. -/
def shortcut (s t : V) (xs : List V) : List V :=
  (xs.filter fun v => decide (v ≠ s ∧ v ≠ t)).dedup

theorem shortcut_spec (c : DirectedMetric V) {s t : V} {xs : List V} (h : Spans s t xs) :
    Hamiltonian s t (shortcut s t xs) ∧
    walkCost c.cost s (shortcut s t xs) t ≤ walkCost c.cost s xs t := by
  refine ⟨⟨?_, List.nodup_dedup _, ?_, ?_⟩,
    shortcut_cost c ((List.dedup_sublist _).trans List.filter_sublist) s t⟩
  · intro v hs ht
    simp [shortcut, h v hs ht, hs, ht]
  · simp [shortcut]
  · simp [shortcut]

end ATSP
