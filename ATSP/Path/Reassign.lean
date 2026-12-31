/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ScaledPlaces
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving arm and transfer payments on an arbitrary rounded ledger -/

set_option synthInstance.maxSize 1024

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion ATSP.Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

variable {σ τ : ℚ}

namespace Adjusted
open Network.Stages
open scoped Classical
variable {B : Adjusted P Y σ τ} {z : B.Z}

def used (z : B.Z) (i : Fin B.n) : Bool :=
  decide (Clip.gateFlow z (i,swing (Option V)) ≠ 0)

def host (z : B.Z) (i : Fin B.n) := (B.a i).host (used (B := B) z i)

def shift (z : B.Z) (g : B.G) := (B.a g.1).shift (used (B := B) z g.1) g.2

namespace Placement
variable (D : Placement B z)
include D

theorem required (i : Fin B.n) : Clip.gateFlow z (i,core (Option V)) = 1 :=
  Clip.required D.free _ rfl

theorem carries (i : Fin B.n) : Clip.gateFlow z (i,host (B := B) z i) ≠ 0 := by
  unfold host Tariff.host
  split
  · next h =>
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  · exact (D.required i).trans_ne one_ne_zero

theorem zero_shift (i : Fin B.n) :
    (∑ g, shift (B := B) z (i,g) * Clip.gateFlow z (i,g)) = 0 := by
  by_cases hm : (B.a i).move && used (B := B) z i
  · have hs : Clip.gateFlow z (i,swing (Option V)) ≠ 0 :=
      of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hm).2
    simp only [shift,Tariff.shift,hm,ite_true,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq',mem_univ,Clip.unit_gate D.free hs,D.required]
    simp
  simp [shift,Tariff.shift,hm]

def grant (g : B.G) := Ledger.entry B.a (D.a g) g + Ledger.exitCost B.a (D.b g) g +
  Ledger.centerCost B.a g + shift (B := B) z g

def rate : Joint B.E B.G → ℚ :=
  Sum.elim B.clip.cost (Sum.elim (fun _ => 0) D.grant)

theorem entry_total :
    ∑ e, B.entry e * B.clip.right z e =
      ∑ g, Ledger.entry B.a (D.a g) g * Clip.gateFlow z g := by
  let d := fun e => (B.line.wire e).2
  let w := fun g => Ledger.entry B.a (D.a g) g
  have he (g) : throughput d (B.clip.right z) g = Clip.gateFlow z g := Clip.right_load D.free g
  have h := through_cost d (B.clip.right z) w
  simp only [he] at h
  convert h using 1
  · refine sum_congr rfl fun e _ => ?_
    by_cases hn : B.clip.right z e = 0
    · simp [hn]
    rw [mul_comm]
    change B.clip.right z e * B.D.arm (Ledger.entry B.a) (B.line.right B.center e)
      (B.line.wire e).2 = _
    cases hw : (B.line.wire e).2 with
    | inl u => simp [d,Ledger.arm,hw]
    | inr g => simp [d,Ledger.arm,hw,w,D.input e g hw hn]
  · exact sum_congr rfl fun _ _ => mul_comm _ _

theorem leaving_total :
    ∑ e, B.leaving e * Clip.left z e =
      ∑ g, Ledger.exitCost B.a (D.b g) g * Clip.gateFlow z g := by
  let d := fun e => (B.line.wire e).1
  let w := fun g => Ledger.exitCost B.a (D.b g) g
  have he (g) : throughput d (Clip.left z) g = Clip.gateFlow z g := Clip.left_load D.free g
  have h := through_cost d (Clip.left z) w
  simp only [he] at h
  convert h using 1
  · refine sum_congr rfl fun e _ => ?_
    by_cases hn : Clip.left z e = 0
    · simp [hn]
    rw [mul_comm]
    change Clip.left z e * B.D.arm (Ledger.exitCost B.a) (B.line.left B.center e)
      (B.line.wire e).1 = _
    cases hw : (B.line.wire e).1 with
    | inl u => simp [d,Ledger.arm,hw]
    | inr g => simp [d,Ledger.arm,hw,w,D.output e g hw hn]
  · exact sum_congr rfl fun _ _ => mul_comm _ _

theorem bill :
    ∑ e, D.rate e * z e = ∑ e, B.graph.cost e * z e := by
  have he : ∑ g, shift (B := B) z g * Clip.gateFlow z g = 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun i _ => D.zero_shift i
  unfold Clip.gateFlow at he
  change _ = ∑ i, B.clip.billed B.entry B.leaving i * z i
  rw [Clip.charges,D.entry_total,D.leaving_total,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [rate,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,zero_add,grant,
    add_mul,sum_add_distrib,he,add_zero,add_assoc]
  rfl

end Placement
end Adjusted
end ATSP.Path.Rooted
