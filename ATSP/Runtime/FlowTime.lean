/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowEncoding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding the instruction budget of the min-cost subroutine -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)



open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

def instructionBound (n m k : ℕ) :=
  50000 * (n+1)^3 * (n+k*(m+1)+4) + 50000 * (n+1)^3

theorem log_cost_le {n L d : ℕ} (h : L ≤ 2^d) :
    Nat.log 2 ((n+1)*(L+1)+2)+1 ≤ n+d+4 := by
  have ha : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hb : L+1 ≤ 2^(d+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow d 2 (by decide)
    omega
  have hc := Nat.mul_le_mul ha hb
  rw [← pow_add] at hc
  have hpos : 2 ≤ 2^(n+(d+1)) :=
    (show 2^1 ≤ 2^(n+(d+1)) from Nat.pow_le_pow_right (by decide) (by omega))
  have hl : (n+1)*(L+1)+2 < 2^(n+(d+1)+2) := by
    rw [pow_add,show (2:ℕ)^2 = 4 from rfl]
    omega
  have hh := Nat.log_lt_of_lt_pow (by omega) hl
  omega

variable {C} {k n : ℕ} [DecidableEq U] (h : Bits C k) (p : U ⊕ E ≃ Fin n)

include h

theorem Bits.max_cost :
    (instanceOf C p).maxAbsCost ≤ 2^(k*(Fintype.card E+1)) :=
  Finset.sup_le fun a _ => h.cost_entry p a.1 a.2

theorem Bits.max_cap : (instanceOf C p).maxCap ≤ 2^k :=
  Finset.sup_le fun a _ => h.cap_entry p a.1 a.2

theorem Bits.time_bound :
    mcfTime n (instanceOf C p).maxAbsCost ≤ instructionBound n (Fintype.card E) k :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (log_cost_le (h.max_cost p))) _

end ATSP.Runtime.Flow
