/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Circuit
public import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shifting lower bounds and preserving signed rational costs -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)



def scale := ∏ e, (C.toll e).den

def cost (e : E) := (C.toll e).num * ((scale C / (C.toll e).den : ℕ) : ℤ)
def capacity (e : E) := (C.high e-C.low e).toNat
def lift (y : E → ℕ) (e : E) : ℚ := C.low e + (y e:ℚ)

theorem scale_pos : 0 < scale C := prod_pos fun i _ => (C.toll i).den_pos

theorem cost_eq (e : E) : (cost C e : ℚ) = (scale C:ℚ)*C.toll e :=
  (Rat.clearDenom_entry (dvd_prod_of_mem (fun i => (C.toll i).den) (mem_univ e))).symm

theorem cost_identity (y : E → ℕ) :
    ((∑ e, (y e:ℤ)*cost C e : ℤ):ℚ) =
      (scale C:ℚ) * (C.bill (lift C y) - C.bill (fun e => C.low e)) := by
  rw [Int.cast_sum,Circuit.bill,Circuit.bill,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Int.cast_mul,Int.cast_natCast,cost_eq,lift]
  ring

theorem cap_eq (e : E) : (capacity C e:ℤ) = C.high e-C.low e := by
  have hh : C.low e ≤ C.high e := by exact_mod_cast (C.range e).1.trans (C.range e).2
  exact Int.toNat_of_nonneg (sub_nonneg.mpr hh)

theorem residual_range (y : E → ℕ) (e : E) :
    y e ≤ capacity C e ↔ (C.low e:ℚ) ≤ lift C y e ∧ lift C y e ≤ (C.high e:ℚ) := by
  have hh : (capacity C e:ℚ) = C.high e - (C.low e:ℚ) := by exact_mod_cast cap_eq C e
  rw [← Nat.cast_le (α := ℚ),hh,lift]
  constructor
  · intro h
    exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by linarith⟩
  · intro h
    linarith only [h.2]

theorem residual_exists {z : E → ℚ} (h : C.Rounding z) :
    ∃ y : E → ℕ, lift C y = z := by
  choose x hx using h.integral
  refine ⟨fun e => ((x e:ℤ)-C.low e).toNat,?_⟩
  funext e
  have he := (h.range e).1
  rw [hx] at he
  have hh : C.low e ≤ (x e:ℤ) := by exact_mod_cast he
  have hq : (((x e:ℤ)-C.low e).toNat:ℚ) = x e - (C.low e:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hh)
  rw [lift,hq,hx]
  ring

theorem rounding_exists [Fintype U] :
    ∃ z, C.Rounding z ∧ C.bill z ≤ C.bill C.mass := by
  let i := Fintype.equivFin E
  let j := Fintype.equivFin U
  obtain ⟨z,hz,hb⟩ := Network.round _ _ _ (C.toll ∘ i.symm) _
    (C.balanced.feasible C.range i j)
  obtain ⟨hc,hr⟩ := hz.pull i j
  refine ⟨fun e => (z (i e):ℚ),⟨hc,hr,?_⟩,?_⟩
  · intro e
    have hh := (hr e).1
    have hl : C.low e ≤ z (i e) := by exact_mod_cast hh
    exact ⟨(z (i e)).toNat,by exact_mod_cast (Int.toNat_of_nonneg ((C.low_nn e).trans hl)).symm⟩
  · unfold Circuit.bill
    rw [← Fintype.sum_equiv i.symm (fun k => C.toll (i.symm k)*(z k:ℚ)) _ (fun k => by simp),
      ← Fintype.sum_equiv i.symm (fun k => C.toll (i.symm k)*C.mass (i.symm k)) _ (fun _ => rfl)]
    exact hb

end ATSP.Runtime.Flow
