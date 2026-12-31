/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowTime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An explicit polynomial word width for the cost-scaling program -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.WordRAM

def overhead (n : ℕ) :=
  8 * (24*n+2) * (n+2) * 3 + 16 * (n+1)^2 * 3 + 32

def machineWidth (n m k : ℕ) := overhead n + wordBits n m k + (1+2*n*n+n)

theorem width_aux {I : CostFlowInstance} {b : ℕ}
    (hc : I.maxAbsCost ≤ 2^b) (hu : I.maxCap ≤ 2^b) :
    I.wordBound < 2^(overhead I.n + b) := by
  have hh : 1 ≤ (2:ℕ)^b := Nat.one_le_pow b _ (by decide)
  have hc' : I.maxAbsCost+2 ≤ 3*2^b := by omega
  have hu' : I.maxCap+2 ≤ 3*2^b := by omega
  rw [pow_add]
  apply lt_of_le_of_lt _
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := overhead I.n)) hh)
  rw [overhead,add_mul,add_mul,Nat.mul_assoc _ 3,Nat.mul_assoc _ 3]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hc') (Nat.mul_le_mul_left _ hu'))
    (Nat.le_mul_of_pos_right _ hh)

variable {C} {k n : ℕ} [DecidableEq U] (h : Bits C k) (p : U ⊕ E ≃ Fin n)

include h

theorem Bits.width_fit :
    Fits (machineWidth n (Fintype.card E) k) (instanceOf C p).wordBound := by
  let b := wordBits n (Fintype.card E) k
  have hm : k ≤ k*(Fintype.card E+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hc : (instanceOf C p).maxAbsCost ≤ 2^b :=
    (h.max_cost p).trans (Nat.pow_le_pow_right (by decide) (by unfold b wordBits; omega))
  have hu : (instanceOf C p).maxCap ≤ 2^b :=
    (h.max_cap p).trans (Nat.pow_le_pow_right (by decide) (by unfold b wordBits; omega))
  exact (width_aux hc hu).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem Bits.input_fit :
    InputFits (machineWidth n (Fintype.card E) k) (instanceOf C p).encode := by
  constructor
  · rw [CostFlowInstance.length_encode]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  · intro z hz
    exact (h.word_fit p z hz).trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_left _ (overhead n)).trans (Nat.le_add_right _ _)))

end ATSP.Runtime.Flow
