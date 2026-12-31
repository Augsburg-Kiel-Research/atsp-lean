/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The matrix objective and the integral optimum -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.Lean.MaxFlow

variable [DecidableEq U] [Fintype U]

theorem total (w : (matrix C).Flow) :
    w.totalCost = ∑ e, (front C w.toFun e:ℤ)*cost C e := by
  unfold CostNetwork.Flow.totalCost
  rw [matrix_eq C w]
  simp only [Fintype.sum_sum_type,matrix,subdivide,nsmul_eq_mul,Int.natCast_zero,
    mul_zero,Finset.sum_const_zero,add_zero,zero_add]
  rw [sum_comm]
  simp [ite_mul,read_front]

theorem matrix_cost (w : (matrix C).Flow) :
    (w.totalCost:ℚ) = (scale C:ℚ) *
      (C.bill (lift C (front C w.toFun)) - C.bill (fun e => C.low e)) := by
  rw [total]
  exact cost_identity C _

theorem encoded_cost {y : E → ℕ} (h : C.Rounding (lift C y)) :
    ((encode C h).totalCost:ℚ) = (scale C:ℚ) *
      (C.bill (lift C y) - C.bill (fun e => C.low e)) := by
  rw [matrix_cost]
  exact congrArg (fun z => (scale C:ℚ) * (C.bill (lift C z) - C.bill (fun e => C.low e)))
    (read_front C y y)

theorem matrix_feasible : Nonempty (matrix C).Flow := by
  obtain ⟨z,hz,_⟩ := rounding_exists C
  obtain ⟨y,rfl⟩ := residual_exists C hz
  exact ⟨encode C hz⟩

theorem matrix_minimum {w : (matrix C).Flow} (h : w.IsMinCost)
    {z : E → ℚ} (hz : C.Rounding z) :
    C.bill (lift C (front C w.toFun)) ≤ C.bill z := by
  obtain ⟨y,rfl⟩ := residual_exists C hz
  have hh : (w.totalCost:ℚ) ≤ (encode C hz).totalCost := by exact_mod_cast h (encode C hz)
  rw [matrix_cost,encoded_cost] at hh
  have hp : (0:ℚ) < scale C := by exact_mod_cast scale_pos C
  exact (sub_le_sub_iff_right _).mp (le_of_mul_le_mul_left hh hp)

theorem matrix_bound {w : (matrix C).Flow} (h : w.IsMinCost) :
    C.bill (lift C (front C w.toFun)) ≤ C.bill C.mass := by
  obtain ⟨z,hz,hb⟩ := rounding_exists C
  exact (matrix_minimum C h hz).trans hb

end ATSP.Runtime.Flow
