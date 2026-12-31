/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowIndex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The explicit flow instance and its decoder -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

variable [DecidableEq U] {n : ℕ} (p : U ⊕ E ≃ Fin n)

abbrev instanceOf : CostFlowInstance := indexed p (matrix C)

/-- Read each subdivided arc on its first half and restore the lower bound. -/
def read (f : Fin n → Fin n → ℕ) : E → ℚ :=
  lift C (fun e => f (p (.inl (C.edge e).1)) (p (.inr e)))

variable [Fintype U]

theorem size : (instanceOf C p).n = Fintype.card U + Fintype.card E := by
  rw [← Fintype.card_sum,Fintype.card_congr p,Fintype.card_fin]

theorem feasible : Nonempty (instanceOf C p).toCostNetwork.Flow :=
  (matrix_feasible C).map (push p (matrix C))

theorem flow_rounding (f : (instanceOf C p).toCostNetwork.Flow) :
    C.Rounding (read C p f.toFun) := decode C (pull p (matrix C) f)

theorem flow_cost (f : (instanceOf C p).toCostNetwork.Flow) :
    (f.totalCost:ℚ) = (scale C:ℚ) *
      (C.bill (read C p f.toFun) - C.bill (fun e => C.low e)) := by
  apply (congrArg (Int.cast : ℤ → ℚ) (pull_total p (matrix C) f).symm).trans
  exact matrix_cost C (pull p (matrix C) f)

theorem flow_exists {z : E → ℚ} (hz : C.Rounding z) :
    ∃ f : (instanceOf C p).toCostNetwork.Flow, read C p f.toFun = z := by
  obtain ⟨y,rfl⟩ := residual_exists C hz
  refine ⟨push p _ (encode C hz),?_⟩
  funext e
  simp [read,lift,push,encode,subdivide]

structure Optimal (z : E → ℚ) : Prop where
  rounded : C.Rounding z
  minimum : ∀ w, C.Rounding w → C.bill z ≤ C.bill w
  bound : C.bill z ≤ C.bill C.mass

theorem minimum {f : (instanceOf C p).toCostNetwork.Flow} (h : f.IsMinCost) :
    Optimal C (read C p f.toFun) := by
  have hh := pull_minimum p (matrix C) h
  exact ⟨flow_rounding C p f,fun _ hz => matrix_minimum C (w := pull p (matrix C) f) hh hz,matrix_bound C (w := pull p (matrix C) f) hh⟩

theorem min_iff (f : (instanceOf C p).toCostNetwork.Flow) :
    f.IsMinCost ↔ Optimal C (read C p f.toFun) := by
  refine ⟨minimum C p,fun h g => ?_⟩
  have hh := h.minimum _ (flow_rounding C p g)
  have he : (f.totalCost:ℚ) ≤ g.totalCost := by
    rw [flow_cost,flow_cost]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_iff_right _).mpr hh) (Nat.cast_nonneg _)
  exact_mod_cast he

end ATSP.Runtime.Flow
