/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ForwardSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Charging the reversed choice on the original boundary labels -/

@[expose] public section
namespace ATSP.Path.Forward
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {K : ℚ} {f g : V → ℚ} {C : Chain hx R}
variable (B : Forward C Y d K f)

def portions (v : R) := (B.trials v).portions (B.trials v).label

def y (v : R) (a : Exits hx v.val) := B.portions (C.next v) (C.pair v a)

def selected (T : Table x Y) (v : R) : Middle x v.val :=
  T.route v.val ((B.trials v).stop,(B.trials v).label.val.1)

theorem feasible (v : R) : Portions (exitPorts hx v.val).trim (B.y v) := by
  have hp : Portions (entryPorts hx (C.next v).val).trim (B.portions (C.next v)) :=
    ((B.trials _).sorted _).toPortions
  refine ⟨fun a => hp.nonneg _,fun a => ?_,?_⟩
  · rw [(C.matched v a).mass]
    exact hp.capacity _
  · exact (Equiv.sum_comp (C.pair v) (B.portions (C.next v))).trans hp.unit

theorem prev_arm (peaks : Peaks hx d f g) (v : R) (a : Exits hx v.val) :
    (d v.val).cost a.val.1 (B.trials v).stop ≤ B.l (C.next v) (C.pair v a) + f v.val := by
  rw [B.fixed,Chain.backCost]
  split
  · next ht =>
    rw [zero_add]
    let q (u) := (d v.val).cost u (B.trials v).stop
    have h₁ (j : Exits hx v.val) : q a.val.1 = q j.val.1 :=
      congrArg q (Subtype.ext ((exit_fixed hx ht _).trans (exit_fixed hx ht _).symm))
    refine le_trans ?_ ((peaks.exit _).1 (B.trials v).stop)
    change q a.val.1 ≤ (exitPorts hx v.val).mean q
    rw [← Ports.trim_mean]
    have he : (exitPorts hx v.val).trim.mean q =
        (exitPorts hx v.val).trim.mean (fun _ => q a.val.1) :=
      sum_congr rfl fun j _ => congrArg (fun z => (exitPorts hx v.val).trim.mass j * z) (h₁ j).symm
    exact (he.trans (Ports.const _ _)).symm.le
  · rw [sub_add_cancel]

noncomputable def expense (v : R) :=
  ∑ a, B.portions v a * ((d v.val).cost (B.trials v).label.val.1 a.val.1 + B.l v a)

theorem selected_payment (peaks : Peaks hx d f g) (T : Table x Y) (v : R) :
    payment C d (B.selected T) B.y v ≤ B.expense (C.next v) + f v.val := by
  have he : (∑ a, B.y v a * f v.val) = f v.val := by
    rw [← sum_mul,(B.feasible v).unit,one_mul]
  conv => rhs; rhs; rw [← he]
  rw [expense,← Equiv.sum_comp (C.pair v),← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [selected,selected,T.start,T.stop]
  change B.y v a * ((d v.val).cost a.val.1 (B.trials v).stop +
      (d (C.next v).val).cost (B.trials (C.next v)).label.val.1 (C.pair v a).val.1) ≤
    B.y v a * ((d (C.next v).val).cost (B.trials (C.next v)).label.val.1 (C.pair v a).val.1 +
      B.l (C.next v) (C.pair v a)) + B.y v a * f v.val
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [B.prev_arm peaks v a]) ((B.feasible v).nonneg a)

theorem raw_score (T : Table x Y) (hd : Internal Y d)
    (hn : ∀ A, 0 ≤ Y A) (hk : 0 ≤ K) (v : R) :
    (B.trials v).saving + f v.val + B.expense v ≤
      (K + 1) * (B.selected T v).covers Y - (B.selected T v).tolls Y := by
  let a := ((B.trials v).stop,(B.trials v).label.val.1)
  have he : (B.selected T v).covers Y =
      (B.selected T v).tolls Y + halfPrice Y a.1.val + halfPrice Y a.2.val :=
    T.coverage_eq hn v.val a
  have hl : (d v.val).cost a.1 a.2 ≤ (B.selected T v).tolls Y := (T.cost_bounds hd hn v.val a).1
  have hc : (B.trials v).saving = K * (d v.val).cost a.1 a.2 +
      (K + 1) * (halfPrice Y a.2.val + halfPrice Y a.1.val) - B.expense v - f v.val :=
    (B.trials v).payment
  rw [he,hc]
  linarith [mul_le_mul_of_nonneg_left hl hk]

theorem actual (peaks : Peaks hx d f g) (T : Table x Y) (hd : Internal Y d)
    (hn : ∀ A, 0 ≤ Y A) (hk : 0 ≤ K) :
    B.scores ≤ netSaving C Y d K (B.selected T) B.y := by
  have hp := sum_le_sum (s := univ) (fun v _ => B.selected_payment peaks T v)
  rw [sum_add_distrib,Equiv.sum_comp C.next B.expense] at hp
  have hs := sum_le_sum (s := univ) (fun v _ => B.raw_score T hd hn hk v)
  rw [sum_add_distrib,sum_add_distrib] at hs
  rw [scores,netSaving,sum_sub_distrib]
  linarith

end ATSP.Path.Forward
