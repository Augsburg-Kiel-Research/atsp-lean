/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Incidences
public import ATSP.Path.Circuit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fractional graph at the component boundaries

Every compulsory return is a single fixed edge flanked by independently
priced arms. Optional returns can be coupled directly using the product
of their two port distributions. Thus their realization requires no
further gate, and their total charge is still bounded by the diameter.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network

abbrev Station (V : Type*) := Arc V × Bool

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}

abbrev Place (R : Finset V) := Station V ⊕ R × Bool
abbrev Coupling (C : Chain hx R) := Σ a : Crossing hx R, Exits hx (C.next a.1).val
abbrev Ticket (C : Chain hx R) :=
  Option (Crossing hx R) ⊕ Crossing hx R ⊕ Crossing hx R ⊕ R ⊕ Coupling C

def ticket (C : Chain hx R) : Ticket C → Place R × Place R
  | .inl a => (.inl (dep a,false),.inl (arr a,true))
  | .inr (.inl a) => (.inl (dep (some a),false),.inr (a.1,false))
  | .inr (.inr (.inl a)) => (.inr (C.next a.1,true),.inl (arr (some a),true))
  | .inr (.inr (.inr (.inl v))) => (.inr (v,false),.inr (v,true))
  | .inr (.inr (.inr (.inr a))) =>
    (.inl (dep (some ⟨C.next a.1.1,a.2⟩),false),.inl (arr (some a.1),true))

def couple (C : Chain hx R) (σ : ℚ) (a : Coupling C) : ℚ :=
  (σ - 2) * q (some a.1) * (exitPorts hx (C.next a.1.1).val).trim.mass a.2

def amount (C : Chain hx R) (P : ReturnPlan hx R) (σ : ℚ) : Ticket C → ℚ
  | .inl none => σ
  | .inl (some a) => P.physical a.1 a.2
  | .inr (.inl a) => P.y a.1 a.2
  | .inr (.inr (.inl a)) => P.y a.1 a.2
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr a))) => couple C σ a

def force (C : Chain hx R) : Ticket C → Bool
  | .inl (some a) => decide (a.2.val.2 = none)
  | .inr (.inr (.inr (.inl _))) => true
  | _ => false

def tollAt (Y : Shore {s,t} → ℚ) : Arc V → ℚ
  | (some i,some j) => toll Y i j
  | _ => 0

def receipt (C : Chain hx R) (P : ReturnPlan hx R) (T : Table x Y) (d : Metrics x) :
    Ticket C → ℚ
  | .inl a => tollAt Y (dep a)
  | .inr (.inl a) => (d a.1.val).cost a.2.val.1 (P.middle a.1).start
  | .inr (.inr (.inl a)) =>
    (d (C.next a.1).val).cost (P.middle (C.next a.1)).stop (C.pair a.1 a.2).val.1
  | .inr (.inr (.inr (.inl v))) => (P.middle v).tolls Y
  | .inr (.inr (.inr (.inr a))) => T.diameter (C.next a.1.1).val

variable (C : Chain hx R) (P : ReturnPlan hx R) {σ : ℚ}

theorem amount_nn (hl : 2 ≤ σ) (e : Ticket C) : 0 ≤ amount C P σ e := by
  rcases e with (_|a)|a|a|v|a
  · exact le_trans (by decide : (0:ℚ) ≤ 2) hl
  · exact sub_nonneg.mpr ((P.feasible a.1).capacity a.2)
  · exact (P.feasible a.1).nonneg a.2
  · exact (P.feasible a.1).nonneg a.2
  · exact zero_le_one
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) a.1.2.property.le) a.2.property.le

theorem amount_one (σ : ℚ) (e : Ticket C) (h : force C e) : amount C P σ e = 1 := by
  rcases e with (_|a)|a|a|v|a <;> try cases h
  · have ht : a.2.val.2 = none := of_decide_eq_true h
    obtain ⟨ht,_⟩ := (exit_cases hx a.1.val a.2).resolve_right (by
      rintro ⟨j,hj,_⟩; cases ht.symm.trans hj)
    have hm : t ∈ component x a.1.val := Eq.mp (congrArg (fun u => u ∈ component x a.1.val) ht) a.2.val.1.property
    exact (P.closing _ hm _).1
  · rfl

theorem q_sum (w : R → ℚ) :
    ∑ a : Crossing hx R, q (some a) * w a.1 = ∑ v, w v := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  simp only [q,← sum_mul]
  rw [(exitPorts hx v.val).trim.unit,one_mul]

theorem y_sum (w : R → ℚ) :
    ∑ a : Crossing hx R, P.y a.1 a.2 * w a.1 = ∑ v, w v := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun v _ => ?_
  change ∑ b, P.y v b * w v = _
  rw [← sum_mul,(P.feasible _).unit,one_mul]

theorem couple_right (σ : ℚ) (w : Crossing hx R → ℚ) :
    ∑ a : Coupling C, couple C σ a * w a.1 =
      ∑ a, (σ - 2) * q (some a) * w a := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  simp only [couple,← sum_mul,← mul_sum]
  rw [(exitPorts hx (C.next a.1).val).trim.unit,mul_one]

theorem couple_left (σ : ℚ) (w : Crossing hx R → ℚ) :
    ∑ a : Coupling C, couple C σ a * w ⟨C.next a.1.1,a.2⟩ =
      ∑ a, (σ - 2) * q (some a) * w a := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sigma]
  let g (v : R) := ∑ b : Exits hx v.val, (σ-2) * q (some (⟨v,b⟩ : Crossing hx R)) * w ⟨v,b⟩
  refine Eq.trans ?_ (Equiv.sum_comp C.next g)
  refine sum_congr rfl fun v _ => ?_
  have h (a : Exits hx v.val) (b : Exits hx (C.next v).val) :
      couple C σ ⟨⟨v,a⟩,b⟩ * w ⟨C.next v,b⟩ = (exitPorts hx v.val).trim.mass a *
        ((σ-2) * (exitPorts hx (C.next v).val).trim.mass b * w ⟨C.next v,b⟩) := by
    unfold couple q; ring
  simp only [h,← mul_sum]
  change ∑ a, (exitPorts hx v.val).trim.mass a * g (C.next v) = _
  rw [← sum_mul,(exitPorts hx v.val).trim.unit,one_mul]

theorem coupled (σ : ℚ) (w : Place R → ℚ) :
    (∑ a : Coupling C, couple C σ a *
      (w (.inl (dep (some ⟨C.next a.1.1,a.2⟩),false)) - w (.inl (arr (some a.1),true)))) =
      ∑ a : Crossing hx R, (σ - 2) * q (some a) *
        (w (.inl (dep (some a),false)) - w (.inl (arr (some a),true))) := by
  simp only [mul_sub,sum_sub_distrib]
  exact congrArg₂ (· - ·)
    (couple_left C σ (fun a => w (.inl (dep (some a),false))))
    (couple_right C σ (fun a => w (.inl (arr (some a),true))))

theorem required_net (w : Place R → ℚ) :
    (∑ a : Crossing hx R, P.y a.1 a.2 *
      (w (.inl (dep (some a),false)) - w (.inr (a.1,false)))) +
    (∑ a : Crossing hx R, P.y a.1 a.2 *
      (w (.inr (C.next a.1,true)) - w (.inl (arr (some a),true)))) +
    (∑ v, (w (.inr (v,false)) - w (.inr (v,true)))) =
    ∑ a : Crossing hx R, P.y a.1 a.2 *
      (w (.inl (dep (some a),false)) - w (.inl (arr (some a),true))) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [y_sum P (fun v => w (.inr (v,false))),y_sum P (fun v => w (.inr (C.next v,true))),
    Equiv.sum_comp C.next (fun v => w (.inr (v,true)))]
  ring

theorem transfer (σ : ℚ) (w : Place R → ℚ) :
    net (ticket C) (amount C P σ) w =
      ∑ a : Option (Crossing hx R), σ * q a * (w (.inl (dep a,false)) - w (.inl (arr a,true))) := by
  simp only [net,Fintype.sum_sum_type,Fintype.sum_option,
    ticket,amount,one_mul]
  rw [coupled C σ w]
  have h (a : Crossing hx R) : P.physical a.1 a.2 =
      σ * q (some a) - P.y a.1 a.2 - (σ-2) * q (some a) := by
    unfold ReturnPlan.physical q
    ring
  simp only [h,sub_mul,sum_sub_distrib,show q (hx := hx) (R := R) none = 1 from rfl,mul_one]
  have hr := required_net C P w
  rw [sum_sub_distrib (f := fun v => w (.inr (v,false)))] at hr
  linarith only [hr]

theorem balance (hr : Representatives x R) (σ : ℚ) (w : Place R → ℚ) :
    net (ticket C) (amount C P σ) w =
      σ * ∑ e, weighted x s t (fun a => w (.inl (a,false)) - w (.inl (a,true))) e := by
  rw [transfer]
  simp only [mul_assoc,← mul_sum,mul_sub,sum_sub_distrib]
  rw [dep_sum hx hr (fun e => w (.inl (e,false))),arr_sum hx hr (fun e => w (.inl (e,true))),
    ← mul_sub,← sum_sub_distrib]
  refine congrArg (σ * ·) (sum_congr rfl fun e _ => ?_)
  unfold weighted
  split <;> simp only [mul_sub,sub_zero]

end ATSP.Path.Rooted
