/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.RootFlows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Closing a path for the cut constraints (Appendix G)

The artificial unit is added to any existing amount on the same pair.
This aggregation is for cut tests only. Realization must keep its label separate.
-/

@[expose] public section
namespace ATSP
open Finset Cslib.Algorithms.Lean.MaxFlow
variable {V : Type*} [DecidableEq V]

def closePath (s t : V) (x : Amount V) : Amount V := x + Pi.single (t,s) 1

variable [Fintype V]

theorem div_closePath (s t : V) (x : Amount V) (v : V) :
    div (closePath s t x) v =
    div x v + ((if v = t then 1 else 0) - (if v = s then 1 else 0)) := by
  unfold closePath
  change realNetOut _ v = realNetOut x v + _
  rw [realNetOut_add, realNetOut_single]

theorem incoming_closePath (s t : V) (x : Amount V) (S : Finset V) :
    incoming (closePath s t x) S = incoming x S + (if s ∈ S ∧ t ∉ S then 1 else 0) := by
  simp only [incoming, closePath, Pi.add_apply, sum_add_distrib]
  congr 1
  by_cases ht : t ∈ S <;> simp [Pi.single_apply, ite_and, ht]

/-- The circulation cut system on the augmented graph is exactly the path cut
system on a nonnegative vector. No metric bound is imposed on the closing arc. -/
theorem pathFeasible_iff_closePath {s t : V} (hst : s ≠ t)
    {x : Amount V} (hn : ∀ e, 0 ≤ x e) :
    PathFeasible s t x ↔ TourFeasible (closePath s t x) := by
  have diag (v : V) : closePath s t x (v,v) = x (v,v) := by
    have ne : (v,v) ≠ (t,s) := fun h =>
      hst ((congrArg Prod.snd h).symm.trans (congrArg Prod.fst h))
    simp [closePath, ne]
  constructor
  · intro h
    have bal (v : V) : div (closePath s t x) v = 0 := by
      rw [div_closePath, h.balance]
      linarith
    have cut (S : Finset V) (hS : S.Nonempty) (ht : t ∉ S) :
        1 ≤ incoming (closePath s t x) S := by
      rw [incoming_closePath]
      by_cases hs : s ∈ S
      · rw [ite_eq_left ⟨hs,ht⟩]
        exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _)
      · simpa [hs] using h.cut S hS hs ht
    refine ⟨fun e => ?_, fun v => (diag v).trans (h.diag v), bal, fun S hS hs => ?_⟩
    · simp only [closePath, Pi.add_apply, Pi.single_apply]
      exact add_nonneg (hn e) (by split <;> simp)
    · by_cases ht : t ∈ S
      · rw [← outgoing_compl, cut_balance bal]
        apply cut
        · exact sdiff_nonempty.mpr fun h => hs (Subset.antisymm (subset_univ S) h)
        · exact fun h => (mem_sdiff.mp h).2 ht
      · exact cut S hS ht
  · intro h
    refine ⟨hst, hn, fun v => (diag v).symm.trans (h.diag v), fun v => ?_, fun S hS hs ht => ?_⟩
    · have eq := h.balance v
      rw [div_closePath] at eq
      linarith
    · have eq := h.cut S hS (fun he => hs (he.symm ▸ mem_univ s))
      simpa [incoming_closePath, hs] using eq

end ATSP
