/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowInstance
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bit bounds for denominator clearing and residual supplies -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)



structure Bits (k : ℕ) : Prop where
  high : ∀ e, (C.high e).natAbs ≤ 2^k
  num : ∀ e, (C.toll e).num.natAbs ≤ 2^k
  den : ∀ e, (C.toll e).den ≤ 2^k

variable {C} {k : ℕ} (h : Bits C k)

include h

theorem Bits.scale_le : scale C ≤ 2^(k*Fintype.card E) := by
  calc
    scale C ≤ ∏ _e : E, (2:ℕ)^k := by
      exact prod_le_prod (fun e _ => h.den e)
    _ = _ := by rw [prod_const,card_univ,← pow_mul]

theorem Bits.low_le (e : E) : C.low e ≤ ((2^k:ℕ):ℤ) := by
  have hh : C.low e ≤ C.high e := by exact_mod_cast (C.range e).1.trans (C.range e).2
  have := h.high e
  omega

theorem Bits.capacity_le (e : E) : capacity C e ≤ 2^k := by
  have hn := C.low_nn e
  have hh := h.high e
  rw [capacity]
  omega

theorem Bits.cost_le (e : E) : (cost C e).natAbs ≤ 2^(k*(Fintype.card E+1)) := by
  rw [cost,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_succ,pow_add,mul_comm (2^_)]
  exact Nat.mul_le_mul (h.num e) ((Nat.div_le_self _ _).trans h.scale_le)

variable [DecidableEq U]

theorem Bits.supply_le (u : U) : (supply C u).natAbs ≤ Fintype.card E*2^k := by
  have bound (g : E → U) :
      0 ≤ (∑ e, if g e = u then C.low e else 0) ∧
      (∑ e, if g e = u then C.low e else 0) ≤ ((Fintype.card E * 2^k:ℕ):ℤ) := by
    constructor
    · exact sum_nonneg fun e _ => by split <;> first | exact C.low_nn e | exact le_rfl
    · have hh := sum_le_card_nsmul univ (fun e => if g e = u then C.low e else 0)
        ((2^k:ℕ):ℤ) (fun e _ => by split; exact h.low_le _; exact Int.natCast_nonneg _)
      simpa only [card_univ,nsmul_eq_mul,Nat.cast_mul] using hh
  have hs := bound (fun e => (C.edge e).1)
  have ht := bound (fun e => (C.edge e).2)
  rw [supply,Int.natAbs_neg,netAt]
  omega

theorem Bits.supply_pow (u : U) :
    (supply C u).natAbs ≤ 2^(Fintype.card E+k) := by
  rw [pow_add]
  exact (h.supply_le u).trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

end ATSP.Runtime.Flow
