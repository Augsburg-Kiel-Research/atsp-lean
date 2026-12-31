/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowOptimal
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Numbering a cost network for the Word-RAM instance -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

variable {W : Type*} {n : ℕ} (p : W ≃ Fin n)

/-- An explicit index equivalence suffices. No numbering is chosen by the solver. -/
abbrev indexed (M : CostNetwork W ℤ) : CostFlowInstance where
  n := n
  cap i j := M.cap (p.symm i) (p.symm j)
  cost i j := M.cost (p.symm i) (p.symm j)
  balance i := M.balance (p.symm i)

variable [Fintype W] (M : CostNetwork W ℤ)

def push (z : M.Flow) : (indexed p M).toCostNetwork.Flow where
  toFun i j := z.toFun (p.symm i) (p.symm j)
  le_cap i j := z.le_cap _ _
  balance_eq i := by
    change (∑ j : Fin n, (z.toFun (p.symm i) (p.symm j):ℤ)) -
      (∑ j : Fin n, (z.toFun (p.symm j) (p.symm i):ℤ)) = M.balance _
    rw [← z.balance_eq (p.symm i)]
    exact congrArg₂ (· - ·) (Fintype.sum_equiv p.symm _ _ fun _ => rfl)
      (Fintype.sum_equiv p.symm _ _ fun _ => rfl)

def pull (z : (indexed p M).toCostNetwork.Flow) : M.Flow where
  toFun u v := z.toFun (p u) (p v)
  le_cap u v := by
    simpa [indexed,CostFlowInstance.toCostNetwork] using z.le_cap (p u) (p v)
  balance_eq u := by
    have hh := z.balance_eq (p u)
    change (∑ j : Fin n, (z.toFun (p u) j:ℤ)) - (∑ j : Fin n, (z.toFun j (p u):ℤ)) =
      M.balance (p.symm (p u)) at hh
    rw [p.symm_apply_apply] at hh
    exact (congrArg₂ (· - ·) (Fintype.sum_equiv p _ _ fun _ => rfl)
      (Fintype.sum_equiv p _ _ fun _ => rfl)).trans hh

theorem push_total (z : M.Flow) :
    (push p M z).totalCost = z.totalCost :=
  Fintype.sum_equiv p.symm _ _ fun _ => Fintype.sum_equiv p.symm _ _ fun _ => rfl

theorem pull_total (z : (indexed p M).toCostNetwork.Flow) :
    (pull p M z).totalCost = z.totalCost := by
  refine Fintype.sum_equiv p _ _ fun u => Fintype.sum_equiv p _ _ fun v => ?_
  simp [pull,indexed,CostFlowInstance.toCostNetwork]

theorem pull_minimum {z : (indexed p M).toCostNetwork.Flow} (h : z.IsMinCost) :
    (pull p M z).IsMinCost := by
  intro w
  rw [pull_total,← push_total p M w]
  exact h _

end ATSP.Runtime.Flow
