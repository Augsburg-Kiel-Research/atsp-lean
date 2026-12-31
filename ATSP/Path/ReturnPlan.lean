/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.BothWays
public import ATSP.Path.Savings
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Return plans, equal portions, and comparisons with the two-direction choices -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {f g : V → ℚ} {C : Chain hx R} {K : ℚ} {L : Fin 2 → List V}

structure ReturnPlan (hx : PathFeasible s t x) (R : Finset V) where
  middle : ∀ v : R, Middle x v.val
  y : ∀ v : R, Exits hx v.val → ℚ
  feasible : ∀ v, Portions (exitPorts hx v.val).trim (y v)

namespace ReturnPlan

noncomputable def saving (P : ReturnPlan hx R) (C : Chain hx R) (Y : Shore {s,t} → ℚ)
    (d : Metrics x) (K : ℚ) := netSaving C Y d K P.middle P.y

noncomputable def ordinary (hx : PathFeasible s t x) (R : Finset V)
    (m : ∀ v, Middle x v) : ReturnPlan hx R where
  middle v := m v.val
  y v := (exitPorts hx v.val).trim.mass
  feasible v := ⟨(exitPorts hx v.val).trim.nonneg,fun i => by
    linarith [(exitPorts hx v.val).trim.nonneg i],(exitPorts hx v.val).trim.unit⟩

theorem ordinary_payment (C : Chain hx R) (d : Metrics x) (m : ∀ v, Middle x v) (v : R) :
    payment C d (ordinary hx R m).middle (ordinary hx R m).y v =
      (exitPorts hx v.val).mean (fun u => (d v.val).cost u (m v.val).start) +
      (entryPorts hx (C.next v).val).mean ((d (C.next v).val).cost (m (C.next v).val).stop) := by
  rw [payment,← Ports.trim_mean (exitPorts hx v.val),← C.pair_mean]
  simp only [mul_add,sum_add_distrib]
  rfl

theorem ordinary_saving (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (m : ∀ v, Middle x v) :
    (ordinary hx R m).saving C Y d K = ∑ v ∈ R, reward hx Y d K (m v) := by
  rw [saving,netSaving,← sum_coe_sort R (fun v => reward hx Y d K (m v))]
  simp only [ordinary_payment,reward,arms,sum_sub_distrib,sum_add_distrib]
  rw [Equiv.sum_comp C.next
    (fun v => (entryPorts hx v.val).mean ((d v.val).cost (m v.val).stop))]
  rfl

theorem table_choice (C : Chain hx R) (peaks : Peaks hx d f g) (T : Table x Y)
    (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A) (hk : 1 ≤ K) :
    ∃ P : ReturnPlan hx R, K * (∑ v ∈ R, T.diameter v) -
        ((∑ v ∈ R, f v) + ∑ v ∈ R, g v) ≤ P.saving C Y d K := by
  let m := fun v => T.route v (T.maximum v).choose
  refine ⟨ordinary hx R m,?_⟩
  rw [ordinary_saving,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun v _ => sub_le_sub (T.estimate hd hn hk v _).2 ?_
  exact add_le_add ((peaks.exit _).1 _) ((peaks.entry _).1 _)

theorem joined_choice (C : Chain hx R) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d f g) (hd : Internal Y d) (T : Table x Y) (pair : Pair x Y L) :
    ∃ P : ReturnPlan hx R, 3 * metPrice Y L - (∑ v ∈ R, T.diameter v) -
        ((∑ v ∈ R, f v) + ∑ v ∈ R, g v) ≤ P.saving C Y d 3 := by
  obtain ⟨m,hc,ht⟩ := T.connectors hr hx H hd pair
  refine ⟨ordinary hx R m,?_⟩
  rw [ordinary_saving]
  have ha (v) : arms (entryPorts hx v) (exitPorts hx v) (d v) (m v).start (m v).stop ≤
      f v + g v := add_le_add ((peaks.exit _).1 _) ((peaks.entry _).1 _)
  have he := sum_le_sum (s := R) (fun v _ => ha v)
  rw [sum_add_distrib] at he
  simp only [reward,sum_sub_distrib,← mul_sum]
  linarith

noncomputable def better (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (P Q : ReturnPlan hx R) :=
  if P.saving C Y d K ≤ Q.saving C Y d K then Q else P

theorem better_saving (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (P Q : ReturnPlan hx R) :
    (better C Y d K P Q).saving C Y d K = max (P.saving C Y d K) (Q.saving C Y d K) := by
  unfold better
  split
  · next h => exact (max_eq_right h).symm
  · next h => exact (max_eq_left (le_of_not_ge h)).symm

end ReturnPlan
end ATSP.Path
