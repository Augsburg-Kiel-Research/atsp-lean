/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnPass
public import ATSP.Runtime.ReturnJoin
public import ATSP.Path.Candidates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Selecting the two return plans of the sharp path bound -/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Prices Prices.Compact

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {vs : List V} {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {π : V → ℚ} {c : DirectedMetric V} {L : Fin 2 → List V} {f g : V → ℚ}

def ordinary (hx : PathFeasible s t x) (R : Finset V)
    (m : ∀ v, Middle x v) : ReturnPlan hx R where
  middle v := m v.val
  y v := exitWeight hx v.val
  feasible v := by
    rw [exitWeight_eq]
    exact (ReturnPlan.ordinary hx R m).feasible v

theorem ordinary_eq (hx : PathFeasible s t x) (R : Finset V) (m : ∀ v, Middle x v) :
    ordinary hx R m = ReturnPlan.ordinary hx R m := by
  simp only [ordinary,exitWeight_eq]
  rfl

variable (C : Chain hx R) (d : Metrics x) (T : Path.Table x (prices p {s,t}))

def arm (vs : List V) (P : ReturnPlan hx R) (v : R) :=
  ∑ a ∈ (exits vs hx v.val).toFinset, P.y v a * ((d v.val).cost a.val.1 (P.middle v).start +
    (d (C.next v).val).cost (P.middle (C.next v)).stop (C.pair v a).val.1)

def saving (vs : List V) (p : Point V) (K : ℚ) (P : ReturnPlan hx R) :=
  ∑ v : R, ((K + 1) * covered p {s,t} (P.middle v).start.val (P.middle v).path -
    Network.charge (Sparse.edge p {s,t}) (P.middle v).start.val (P.middle v).path - arm C d vs P v)

theorem saving_eq (full : ∀ i, i ∈ vs) (p : Point V) (K : ℚ) (P : ReturnPlan hx R) :
    saving C d vs p K P = P.saving C (prices p {s,t}) d K := by
  rw [saving,ReturnPlan.saving,netSaving,covered_eq,Sparse.edge_eq]
  refine sum_congr rfl fun v _ => ?_
  rw [arm,set_eq (exits_full full hx v.val)]
  rfl

def prefer (vs : List V) (p : Point V) (K : ℚ) (P Q : ReturnPlan hx R) :=
  if saving C d vs p K P ≤ saving C d vs p K Q then Q else P

theorem prefer_spec (full : ∀ i, i ∈ vs) (p : Point V) (K : ℚ) (P Q : ReturnPlan hx R) :
    (prefer C d vs p K P Q).saving C (prices p {s,t}) d K =
      max (P.saving C (prices p {s,t}) d K) (Q.saving C (prices p {s,t}) d K) := by
  rw [prefer,saving_eq C d full,saving_eq C d full]
  exact ReturnPlan.better_saving _ _ _ _ _ _

def longest (full : ∀ i, i ∈ vs) (hx : PathFeasible s t x) (R : Finset V) :=
  ordinary hx R (fun v => T.route v (extreme T full v))

theorem longest_spec (full : ∀ i, i ∈ vs) (h : Peaks hx d f g)
    (hd : Internal (prices p {s,t}) d) (hn : ∀ A, 0 ≤ prices p {s,t} A) :
    2.807 * (∑ v ∈ R, T.diameter v) - ((∑ v ∈ R, f v) + ∑ v ∈ R, g v) ≤
      (longest T full hx R).saving C (prices p {s,t}) d 2.807 := by
  rw [longest,ordinary_eq,ReturnPlan.ordinary_saving,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  have he := (T.estimate hd hn (show (1:ℚ) ≤ 2.807 by norm_num) v (extreme T full v)).2
  rw [← extreme_spec T full v]
  exact sub_le_sub he (add_le_add ((h.exit _).1 _) ((h.entry _).1 _))

def joined (hx : PathFeasible s t x) (R : Finset V) (pair : Pair x (prices p {s,t}) L) :=
  ordinary hx R (join T hx pair)

theorem joined_spec (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (h : Peaks hx d f g) (hd : Internal (prices p {s,t}) d) (pair : Pair x (prices p {s,t}) L) :
    3 * metPrice (prices p {s,t}) L - (∑ v ∈ R, T.diameter v) -
        ((∑ v ∈ R, f v) + ∑ v ∈ R, g v) ≤
      (joined T hx R pair).saving C (prices p {s,t}) d 3 := by
  let m := join T hx pair
  obtain ⟨hc,ht⟩ := join_spec T hr hx H hd pair
  rw [joined,ordinary_eq,ReturnPlan.ordinary_saving]
  have ha (v) : arms (entryPorts hx v) (exitPorts hx v) (d v) (m v).start (m v).stop ≤
      f v + g v := add_le_add ((h.exit _).1 _) ((h.entry _).1 _)
  have he := sum_le_sum (s := R) (fun v _ => ha v)
  rw [sum_add_distrib] at he
  simp only [Path.reward,sum_sub_distrib,← mul_sum]
  unfold m at he
  linarith

def scaled (full : ∀ i, i ∈ vs) : ReturnPlan hx R :=
  let b := backward C d (entryPeak full hx d) full p 2.807
  let a := forward C d (exitPeak full hx d) full p 2.807
  let B : ReturnPlan hx R := ⟨b.selected T,b.y,b.feasible⟩
  let A : ReturnPlan hx R := ⟨a.selected T,a.y,a.feasible⟩
  prefer C d vs p 2.807 (longest T full hx R) (prefer C d vs p 2.807 B A)

theorem selection (full : ∀ i, i ∈ vs) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (hd : Internal (prices p {s,t}) d) (pair : Pair x (prices p {s,t}) L) :
    min (scaledCharge C T d π (scaled C d T full))
      (doubleCharge C (prices p {s,t}) d π (joined T hx R pair)) ≤ 8.995130 * price c.cost x := by
  let Y := prices p {s,t}
  let b := backward C d (entryPeak full hx d) full p 2.807
  let a := forward C d (exitPeak full hx d) full p 2.807
  let B : ReturnPlan hx R := ⟨b.selected T,b.y,b.feasible⟩
  let A : ReturnPlan hx R := ⟨a.selected T,a.y,a.feasible⟩
  let M := longest T full hx R
  let Q := joined T hx R pair
  let P := scaled C d T full
  have hp := peaks full hx d
  have hm := longest_spec C d T full hp hd H.nonneg
  have hq := joined_spec C d T hr H hp hd pair
  have he : P.saving C Y d 2.807 =
      max (M.saving C Y d 2.807) (max (B.saving C Y d 2.807) (A.saving C Y d 2.807)) := by
    unfold P scaled Y
    rw [prefer_spec C d full,prefer_spec C d full]
  have hb : B.saving C Y d 2.807 ≤ P.saving C Y d 2.807 := by
    rw [he]; exact le_max_of_le_right (le_max_left _ _)
  have ha : A.saving C Y d 2.807 ≤ P.saving C Y d 2.807 := by
    rw [he]; exact le_max_of_le_right (le_max_right _ _)
  have ht := hm.trans (show M.saving C Y d 2.807 ≤ P.saving C Y d 2.807 by
    rw [he]; exact le_max_left _ _)
  have hboth := both_ways hr H hp hd T b a (S := P.saving C Y d 2.807) hb ha
  dsimp only at hboth
  rw [← path_value H] at hboth
  rw [← path_value H]
  have hl := pair.lower H
  have hu := pair.covered H.nonneg
  have hn := sum_nonneg (s := univ) (fun A _ => H.nonneg A)
  have h₁ := min_le_left (scaledCharge C T d π P) (doubleCharge C Y d π Q)
  have h₂ := min_le_right (scaledCharge C T d π P) (doubleCharge C Y d π Q)
  have result := Certificate.PathBound.combine hn hl hu hboth
    (by unfold Certificate.PathBound.K Certificate.PathBound.B; linarith only [ht])
    (cost := min (scaledCharge C T d π P) (doubleCharge C Y d π Q))
    (by
      refine h₁.trans ?_
      unfold scaledCharge Certificate.PathBound.μ Certificate.PathBound.B Y
      linarith)
    (by
      refine h₂.trans ?_
      unfold doubleCharge Y Q
      linarith only [hq])
  linarith only [result]

end ATSP.Runtime.Return
