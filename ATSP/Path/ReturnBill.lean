/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ReturnGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the return graph at any scale -/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable (C : Chain hx R) (P : ReturnPlan hx R) (T : Table x Y) (d : Metrics x) {σ : ℚ}

theorem tollAt_nn (hy : ∀ A, 0 ≤ Y A) (a : Arc V) : 0 ≤ tollAt Y a := by
  rcases a with ⟨_|i,_|j⟩ <;> first | exact le_rfl | exact toll_nonneg hy _ _

theorem tollAt_sum (s t : V) (x : Amount V) (Y : Shore {s,t} → ℚ) :
    (∑ e, subdivide s t x e * tollAt Y e) = price (toll Y) x := by
  rw [Fintype.sum_prod_type,price]
  simp only [Fintype.sum_option,tollAt,subdivide,mul_zero,sum_const_zero,zero_add]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem physical_bill (hr : Representatives x R) (hy : ∀ A, 0 ≤ Y A) (hl : 2 ≤ σ) :
    ∑ a : Option (Crossing hx R), receipt C P T d (.inl a) * amount C P σ (.inl a) ≤
      σ * ∑ e, weighted x s t (tollAt Y) e := by
  rw [← dep_sum hx hr,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [receipt,← mul_assoc,mul_comm (tollAt Y _)]
  refine mul_le_mul_of_nonneg_right ?_ (tollAt_nn hy _)
  rcases a with _|a
  · simp [amount,q]
  · exact (sub_le_self _ ((P.feasible a.1).nonneg a.2)).trans
      (mul_le_mul_of_nonneg_right hl a.2.property.le)

theorem optional_bill (σ : ℚ) :
    ∑ a : Coupling C, T.diameter (C.next a.1.1).val * couple C σ a =
      ∑ v : R, (σ - 2) * T.diameter v.val := by
  refine Eq.trans (sum_congr rfl fun a _ => mul_comm _ _) ?_
  rw [couple_right C σ (fun a => T.diameter (C.next a.1).val)]
  simp only [mul_assoc,← mul_sum]
  rw [q_sum (hx := hx) (fun v : R => T.diameter (C.next v).val),
    Equiv.sum_comp C.next (fun v => T.diameter v.val)]

theorem arm_bill :
    (∑ a : Crossing hx R, (d a.1.val).cost a.2.val.1 (P.middle a.1).start * P.y a.1 a.2) +
      (∑ a : Crossing hx R, (d (C.next a.1).val).cost (P.middle (C.next a.1)).stop
        (C.pair a.1 a.2).val.1 * P.y a.1 a.2) = ∑ v : R, payment C d P.middle P.y v := by
  rw [← sum_add_distrib,Fintype.sum_sigma]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [← add_mul,mul_comm]

theorem return_bill (hr : Representatives x R) (hy : ∀ A, 0 ≤ Y A) (hl : 2 ≤ σ) :
    ∑ e, receipt C P T d e * amount C P σ e ≤
      σ * (∑ e, weighted x s t (tollAt Y) e) + returns C T d P σ := by
  rw [Fintype.sum_sum_type]
  refine add_le_add (physical_bill C P T d hr hy hl) (le_of_eq ?_)
  simp only [Fintype.sum_sum_type,receipt,amount,mul_one,returns,sum_add_distrib]
  rw [optional_bill C T σ,← add_assoc,← add_assoc,arm_bill C P d,add_comm
    (∑ v, payment C d P.middle P.y v)]

end ATSP.Path.Rooted
