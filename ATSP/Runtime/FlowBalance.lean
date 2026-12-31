/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowShift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The residual supply at an original vertex -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


variable [DecidableEq U]

def netAt {R : Type*} [AddCommGroup R] (x : E → R) (u : U) : R :=
  (∑ e, if (C.edge e).1 = u then x e else 0) -
    ∑ e, if (C.edge e).2 = u then x e else 0

def supply (u : U) : ℤ := -netAt C C.low u

theorem netAt_add {R : Type*} [AddCommGroup R] (x y : E → R) (u : U) :
    netAt C (fun e => x e+y e) u = netAt C x u + netAt C y u := by
  have hh (P : Prop) [Decidable P] (a b : R) :
      (if P then a+b else 0) = (if P then a else 0)+(if P then b else 0) := by
    split <;> simp
  simp only [netAt,hh,sum_add_distrib]
  abel

theorem netAt_cast (x : E → ℤ) (u : U) :
    (↑(netAt C x u) : ℚ) = netAt C (fun e => (x e:ℚ)) u := by
  simp [netAt]

theorem netAt_lift (y : E → ℕ) (u : U) :
    netAt C (lift C y) u = ((netAt C (fun e => (y e:ℤ)) u - supply C u:ℤ):ℚ) := by
  rw [Int.cast_sub,supply,Int.cast_neg,netAt_cast,netAt_cast,sub_neg_eq_add,add_comm]
  simp only [Int.cast_natCast]
  exact netAt_add C (fun e => (C.low e:ℚ)) (fun e => (y e:ℚ)) u

variable [Fintype U]

theorem circulation_iff (z : E → ℚ) :
    Circulation C.edge z ↔ ∀ u, netAt C z u = 0 := by
  constructor
  · intro h u
    have hh := h (fun i => if i = u then 1 else 0)
    simpa only [net,netAt,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero] using hh
  · intro h p
    have hh : ∑ u, netAt C z u * p u = 0 := by simp [h]
    simp only [netAt,sub_mul,sum_mul,sum_sub_distrib,ite_mul,zero_mul] at hh
    rw [sum_comm,sum_comm (s := (univ : Finset U))] at hh
    simpa [net,mul_sub,sum_sub_distrib] using hh

theorem residual_balance (y : E → ℕ) :
    Circulation C.edge (lift C y) ↔
      ∀ u, netAt C (fun e => (y e:ℤ)) u = supply C u := by
  rw [circulation_iff]
  simp only [netAt_lift,Int.cast_eq_zero,sub_eq_zero]

theorem residual_iff (y : E → ℕ) :
    C.Rounding (lift C y) ↔ (∀ e, y e ≤ capacity C e) ∧
      ∀ u, netAt C (fun e => (y e:ℤ)) u = supply C u := by
  constructor
  · intro h
    exact ⟨fun e => (residual_range C y e).mpr (h.range e),
      (residual_balance C y).mp h.conserved⟩
  · rintro ⟨hp,hb⟩
    refine ⟨(residual_balance C y).mpr hb,fun e => (residual_range C y e).mp (hp e),?_⟩
    intro e
    refine ⟨(C.low e).toNat+y e,?_⟩
    have hh : ((C.low e).toNat:ℚ) = C.low e := by exact_mod_cast Int.toNat_of_nonneg (C.low_nn e)
    rw [lift,Nat.cast_add,hh]

end ATSP.Runtime.Flow
