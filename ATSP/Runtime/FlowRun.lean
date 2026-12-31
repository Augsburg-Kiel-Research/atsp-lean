/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowInstance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A witnessed execution of the circulation rounding step -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

abbrev Answer (I : CostFlowInstance) :=
  (Fin I.n → Fin I.n → ℕ) × (Fin I.n → ℤ)

abbrev Procedure := (I : CostFlowInstance) → Option (Answer I)

structure Correct (solve : Procedure) : Prop where
  none : ∀ I, solve I = none ↔ ¬ Nonempty I.toCostNetwork.Flow
  some : ∀ I a, solve I = some a →
    ∃ f : I.toCostNetwork.Flow, f.toFun = a.1 ∧ f.IsMinCost

variable [DecidableEq U] {n : ℕ} (p : U ⊕ E ≃ Fin n)

def run (solve : Procedure) : E → ℚ :=
  match solve (instanceOf C p) with
  | none => fun _ => 0
  | some a => read C p a.1

variable [Fintype U] {solve : Procedure}

theorem run_witness (h : Correct solve) :
    ∃ a : Answer (instanceOf C p), solve (instanceOf C p) = some a ∧
      run C p solve = read C p a.1 ∧ Optimal C (read C p a.1) := by
  cases hs : solve (instanceOf C p) with
  | none => exact ((h.none _).mp hs (feasible C p)).elim
  | some a =>
    obtain ⟨f,hf,hm⟩ := h.some _ _ hs
    refine ⟨a,rfl,?_,?_⟩
    · rw [run,hs]
    · rw [← hf]
      exact minimum C p hm

theorem run_optimal (h : Correct solve) : Optimal C (run C p solve) := by
  obtain ⟨a,_,he,hf⟩ := run_witness C p h
  exact he.symm ▸ hf

variable {V : Type*} [DecidableEq V] [Fintype V] {c : DirectedMetric V} {fixed : ℚ}

theorem run_decodes (h : Correct solve) (hd : C.Decodes c fixed) :
    ∃ (s : U → V) (w : E → List V) (Z : Finset V),
      (∀ e, run C p solve e ≠ 0 → finish (s (C.edge e).1) (w e) = s (C.edge e).2) ∧
      (∑ e, charge c.cost (s (C.edge e).1) (w e) * run C p solve e) ≤
        fixed + C.bill C.mass ∧ Attachment.Layered (C.result (run C p solve) s w) Z := by
  have hh := run_optimal C p h
  obtain ⟨s,w,Z,he,hw,hz⟩ := hd _ hh.rounded
  exact ⟨s,w,Z,he,hw.trans (add_le_add_right hh.bound _),hz⟩

end ATSP.Runtime.Flow
