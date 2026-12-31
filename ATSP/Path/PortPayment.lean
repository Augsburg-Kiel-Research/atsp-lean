/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Peaks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Charging the selected portions to the two adjacent returns

Each exterior label corresponds to one actual physical boundary arc,
except for the fixed terminal pair. The two sides use the same portion.
The residual allowance cancels over the successor permutation.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {K : ℚ} {F G : V → ℚ} {C : Chain hx R}

noncomputable def payment (C : Chain hx R) (d : Metrics x) (m : ∀ v : R, Middle x v.val)
    (y : ∀ v : R, Exits hx v.val → ℚ) (v : R) :=
  ∑ a, y v a * ((d v.val).cost a.val.1 (m v).start +
    (d (C.next v).val).cost (m (C.next v)).stop (C.pair v a).val.1)

noncomputable def netSaving (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x) (K : ℚ)
    (m : ∀ v : R, Middle x v.val) (y : ∀ v : R, Exits hx v.val → ℚ) :=
  ∑ v, ((K + 1) * (m v).covers Y - (m v).tolls Y - payment C d m y v)

namespace Backward
variable (B : Backward C Y d K G)

def y (v : R) := (B.trials v).portions (B.trials v).label

def selected (T : Table x Y) (v : R) : Middle x v.val :=
  T.route v.val ((B.trials v).label.val.1,(B.trials v).stop)

theorem feasible (v : R) : Portions (exitPorts hx v.val).trim (B.y v) :=
  ((B.trials v).sorted _).toPortions

theorem next_arm (peaks : Peaks hx d F G) (v : R) (a : Exits hx v.val) :
    (d (C.next v).val).cost (B.trials (C.next v)).stop (C.pair v a).val.1 ≤
      B.l v a + G (C.next v).val := by
  rw [B.fixed v,Chain.context]
  split
  · next ht =>
    rw [zero_add]
    let g := (d (C.next v).val).cost (B.trials (C.next v)).stop
    have hs := ((C.step v).ends hx).mp ht
    have h₁ (j : Entrances hx (C.next v).val) :
        g (C.pair v a).val.1 = g j.val.1 :=
      congrArg g (Subtype.ext ((entrance_fixed hx hs _).trans (entrance_fixed hx hs _).symm))
    refine le_trans ?_ ((peaks.entry _).1 (B.trials (C.next v)).stop)
    change _ ≤ (entryPorts hx (C.next v).val).mean g
    rw [← Ports.trim_mean]
    have he : (entryPorts hx (C.next v).val).trim.mean g =
        (entryPorts hx (C.next v).val).trim.mean (fun _ => g (C.pair v a).val.1) :=
      sum_congr rfl fun j _ => congrArg (fun z => (entryPorts hx (C.next v).val).trim.mass j * z)
        (h₁ j).symm
    exact (he.trans (Ports.const _ _)).symm.le
  · rw [sub_add_cancel]

theorem selected_payment (peaks : Peaks hx d F G) (T : Table x Y) (v : R) :
    payment C d (B.selected T) B.y v ≤
      (∑ a, B.y v a * ((d v.val).cost a.val.1 (B.trials v).label.val.1 + B.l v a)) +
        G (C.next v).val := by
  have he : (∑ a, B.y v a * G (C.next v).val) = G (C.next v).val := by
    rw [← sum_mul,(B.feasible v).unit,one_mul]
  conv => rhs; rhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [selected,selected,T.start,T.stop,← mul_add,add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (B.next_arm peaks v a) _) ((B.feasible v).nonneg a)

theorem local_score (peaks : Peaks hx d F G) (T : Table x Y) (hd : Internal Y d)
    (hn : ∀ A, 0 ≤ Y A) (hk : 0 ≤ K) (v : R) :
    (B.trials v).saving + G v.val - G (C.next v).val ≤
      (K + 1) * (B.selected T v).covers Y - (B.selected T v).tolls Y -
        payment C d (B.selected T) B.y v := by
  let a := ((B.trials v).label.val.1,(B.trials v).stop)
  have he : (B.selected T v).covers Y =
      (B.selected T v).tolls Y + halfPrice Y a.1.val + halfPrice Y a.2.val :=
    T.coverage_eq hn v.val a
  have hl : (d v.val).cost a.1 a.2 ≤ (B.selected T v).tolls Y := (T.cost_bounds hd hn v.val a).1
  have hc : (B.trials v).saving = K * (d v.val).cost a.1 a.2 +
      (K + 1) * (halfPrice Y a.1.val + halfPrice Y a.2.val) -
      (∑ j, B.y v j * ((d v.val).cost j.val.1 a.1 + B.l v j)) - G v.val :=
    (B.trials v).payment
  rw [he,hc]
  unfold a at *
  linarith [B.selected_payment peaks T v,mul_le_mul_of_nonneg_left hl hk]

theorem actual (peaks : Peaks hx d F G) (T : Table x Y) (hd : Internal Y d)
    (hn : ∀ A, 0 ≤ Y A) (hk : 0 ≤ K) :
    (∑ v, (B.trials v).saving) ≤ netSaving C Y d K (B.selected T) B.y := by
  have hs := sum_le_sum (s := univ) (fun v _ => B.local_score peaks T hd hn hk v)
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp C.next (fun v => G v.val),
    add_sub_cancel_right] at hs
  exact hs

end Backward
end ATSP.Path
