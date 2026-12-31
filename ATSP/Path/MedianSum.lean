/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Peaks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The backward trials summed over the entire support chain

The same choice of trials supplies every inequality, including the location
of the next walk's endpoint. Each maximum and minimum is attained.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {K : ℚ} {F G : V → ℚ} {C : Chain hx R}

namespace Backward
variable (B : Backward C Y d K G)

noncomputable def trialValue (v : R) :=
  trialMean (exitPorts hx v.val).trim (d v.val) (B.l v) (B.trials v).b

noncomputable def scores : ℚ := ∑ v : R, (B.trials v).saving

theorem average_sum (peaks : Peaks hx d F G) (hk : 0 ≤ K) (hn : ∀ A, 0 ≤ Y A) :
    K * (∑ v ∈ R, F v) - (∑ v ∈ R, G v) - B.scores ≤ ∑ v, B.trialValue v := by
  have he := sum_le_sum (s := univ) (fun v _ => B.average peaks hk hn v)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_coe_sort R F,sum_coe_sort R G] at he
  exact he

theorem local_bound (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d F G) (hd : Internal Y d)
    {A E L U : ℚ} (v : R)
    (ha : Extremes (exitAdj Y π : Exits hx v.val → ℚ) A E)
    (hm : Extremes (B.trials v).height L U) :
    72 / 25 * B.trialValue v ≤ innerCost x c v.val +
      77 / 200 * (E - A) + 24 / 125 * U + 7 / 25 * (U - L) := by
  have hclosed : TourFeasible (closed (entryPorts hx v.val)
      (exitPorts hx v.val).trim (interior (component x v.val) x)) := by
    have eq : closed (entryPorts hx v.val) (exitPorts hx v.val).trim (interior (component x v.val) x) =
        closed (entryPorts hx v.val) (exitPorts hx v.val) (interior (component x v.val) x) := by
      funext a
      rcases a with ⟨_|i,_|j⟩ <;> simp only [closed,Ports.trim_at]
    rw [eq]
    exact closed_feasible hx _
  exact median_bound _ hclosed (hd v.val)
    (c := restrictCost (component x v.val) c.cost) (ψ := fun i => potential Y π i.val)
    (fun _ _ => c.nonneg _ _) (fun _ _ h => arc_cost H h) (B.trials v).medians
    (B.context_mean peaks v) (fun i => halfPrice Y i.val) (fun _ => half_nonneg H.nonneg _)
    ha.bounds hm.bounds

/-- Lemma 19, both (37) and (38). -/
theorem median_sum (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d F G) (hd : Internal Y d) (hk : 0 ≤ K) (T : Table x Y)
    {A E : V → ℚ} (ha : ∀ v, Extremes (exitAdj Y π : Exits hx v → ℚ) (A v) (E v)) :
    ∃ U J : R → ℚ, (∀ v, 0 ≤ J v) ∧
      (∀ v, 72 / 25 * B.trialValue v ≤ innerCost x c v.val +
        77 / 200 * (E v.val - A v.val) + 24 / 125 * U v + 7 / 25 * J v) ∧
      (∑ v, U v) ≤ 2 * (∑ v ∈ R, T.diameter v) - ∑ v ∈ R, G v ∧
      (K + 1) * (∑ v, J v) ≤ B.scores + 2 * (∑ v ∈ R, T.diameter v) := by
  choose L U hm using fun v : R => extremes (exitPorts hx v.val).trim.nonempty (B.trials v).height
  let J (v : R) := U v - L v
  have hn (v) : 0 ≤ J v := by
    obtain ⟨j,hj⟩ := (hm v).min
    exact sub_nonneg.mpr (hj.symm.trans_le ((hm v).bounds j).2)
  have he (v : R) : U v ≤ T.diameter v.val + (T.diameter (C.next v).val - G (C.next v).val) := by
    obtain ⟨j,hj⟩ := (hm v).max
    exact hj.symm.trans_le (B.height_le peaks T hd H.nonneg v j)
  have hu : (∑ v, U v) ≤ 2 * (∑ v ∈ R, T.diameter v) - ∑ v ∈ R, G v := by
    have hs := sum_le_sum (s := univ) (fun v _ => he v)
    rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp C.next (fun v => T.diameter v.val),
      Equiv.sum_comp C.next (fun v => G v.val),sum_coe_sort R T.diameter,sum_coe_sort R G] at hs
    linarith
  refine ⟨U,J,hn,fun v => B.local_bound H peaks hd v (ha _) (hm v),hu,?_⟩
  have hr (v : R) : (K + 1) * J v ≤ (B.trials v).saving + G v.val + U v := by
    obtain ⟨i,hi⟩ := (hm v).min
    obtain ⟨j,hj⟩ := (hm v).max
    rw [show J v = U v - L v from rfl,← hi,← hj]
    exact (B.trials v).range_le hk (fun _ => half_nonneg H.nonneg _) _ _
  have hs := sum_le_sum (s := univ) (fun v _ => hr v)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_coe_sort R G] at hs
  unfold scores
  linarith

end Backward
end ATSP.Path
