/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Circulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Linear accounting for both arms on the integral network -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

set_option synthInstance.maxSize 512
namespace Ledger
variable (D : Ledger x T σ τ)

abbrev left := D.line.left (Layout.center n)
abbrev right := D.line.right (Layout.center n)
abbrev leg := D.line.leg (Layout.center n)
abbrev port := Place V D.Label (n+n) ⊕ Key V n

def arm (f : V → Key V n → ℚ) (v : V) : D.port → ℚ := Sum.elim (fun _ => 0) (f v)

def fee (o : Bool) (f : V → Key V n → ℚ) (e : D.E) :=
  if o then D.arm f (D.left e) (D.line.wire e).1 else D.arm f (D.right e) (D.line.wire e).2

theorem tap (f : V → Key V n → ℚ) (v) (a : D.Label) (i : Fin (n+n)) (o : Bool) :
    D.arm f v (D.line.tap a i o) = D.line.assign o (f v) a i := by
  unfold Line.tap Line.assign
  cases D.line.action a i <;> rfl

theorem fee_total (o : Bool) (f : V → Key V n → ℚ) :
    ∑ e, D.fee o f e * D.line.mass e = D.localSum o f := by
  rw [← D.weighted,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  cases o
  · rw [Fin.sum_univ_castSucc]
    have stop : D.fee false f (a,Fin.last (n+n)) = 0 := by
      simp only [fee,Bool.false_eq_true,ite_false,Line.stop]; rfl
    rw [stop,zero_mul,add_zero]
    refine sum_congr rfl fun i _ => ?_
    simp only [fee,Bool.false_eq_true,ite_false,Line.before,tap,Line.mass,right,mul_comm]
  · rw [Fin.sum_univ_succ]
    have start : D.fee true f (a,0) = 0 := by
      simp only [fee,ite_true,Line.start]; rfl
    rw [start,zero_mul,zero_add]
    refine sum_congr rfl fun i _ => ?_
    simp only [fee,ite_true,Line.after,tap,Line.mass,left,Line.site,mul_comm]

def wirePrice (c : V → V → ℚ) (a b : V → Key V n → ℚ) (e : D.E) :=
  charge c (D.left e) (D.leg e) + D.fee false a e + D.fee true b e

theorem physical (c : V → V → ℚ) :
    ∑ e, charge c (D.left e) (D.leg e) * D.line.mass e = σ * price c x := by
  rw [D.line.physical]
  simp only [line,mul_comm (c _ _) (σ * _)]
  rw [aggregate D.zero D.feasible.nonneg D.full (fun e => c e.1 e.2)]
  rw [price,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem invoice (c : V → V → ℚ) (a b : V → Key V n → ℚ) (v : Key V n → ℚ) :
    (D.gates.circuit (D.wirePrice c a b) v).bill (D.gates.circuit (D.wirePrice c a b) v).mass =
      σ * price c x + D.localSum false a + D.localSum true b + ∑ k, v k * D.load k := by
  rw [Gates.bill]
  change (∑ e, D.wirePrice c a b e * D.line.mass e) + (∑ k, v k * D.load k) = _
  simp only [wirePrice,add_mul,sum_add_distrib,fee_total,physical]

end Ledger

end ATSP.Scaled
