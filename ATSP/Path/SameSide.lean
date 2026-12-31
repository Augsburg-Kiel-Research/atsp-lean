/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ComponentPrice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Same-side distances across all support components (Lemma 16) -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

abbrev Metrics (x : Amount V) := ∀ v, DirectedMetric (component x v)

def Internal (Y : Shore {s,t} → ℚ) (d : Metrics x) : Prop :=
  ∀ v, Distances (interior (component x v) x) (restrictCost (component x v) (toll Y)) (d v)

theorem internal_metrics (x : Amount V) (hn : ∀ A, 0 ≤ Y A) :
    ∃ d : Metrics x, Internal Y d := by
  choose d hd using fun v => exists_distances (interior (component x v) x)
    (restrictCost (component x v) (toll Y)) (fun _ _ => toll_nonneg hn _ _)
    (restricted_strong (strong_component x v))
  exact ⟨d,hd⟩

noncomputable def forward (hx : PathFeasible s t x) (d : Metrics x) (v : V) :=
  between (entryPorts hx v) (exitPorts hx v) (d v).cost

noncomputable def tails (hx : PathFeasible s t x) (d : Metrics x) (v : V) :=
  between (exitPorts hx v) (exitPorts hx v) (d v).cost

noncomputable def heads (hx : PathFeasible s t x) (d : Metrics x) (v : V) :=
  between (entryPorts hx v) (entryPorts hx v) (d v).cost

variable {d : Metrics x}

/-- Component cost identity at the start of Appendix I. -/
theorem inner_eq (hx : PathFeasible s t x) (H : System (terminals s t) (arcCost c) x Y π)
    (v : V) :
    innerCost x c v = componentMass x Y v - fee hx Y v +
      (exitPorts hx v).mean (fun i => potential Y π i.val) -
      (entryPorts hx v).mean (fun i => potential Y π i.val) := by
  rw [mass_eq hx H,add_sub_cancel_right]
  exact internal_shift _ _ (closed_feasible hx v) _ _ _ (fun _ _ h => arc_cost H h)

/-- Equation (30), the two local inequalities, and a comparison using
nonnegativity of the original metric on each support walk separately. -/
theorem local_side (hx : PathFeasible s t x) (H : System (terminals s t) (arcCost c) x Y π)
    (hd : Internal Y d) (v : V) :
    (∀ i, fee hx Y v + (entryPorts hx v).mean (fun j => (d v).cost j i) +
      (exitPorts hx v).mean ((d v).cost i) ≤ componentMass x Y v) ∧
    tails hx d v ≤ componentMass x Y v - fee hx Y v - forward hx d v ∧
    heads hx d v ≤ componentMass x Y v - fee hx Y v - forward hx d v ∧
    componentMass x Y v ≤ fee hx Y v + forward hx d v + innerCost x c v := by
  obtain ⟨ha,hb,hc,he,_⟩ := same_side_cost _ _ (closed_feasible hx v) (hd v)
    (c := restrictCost (component x v) c.cost) (ψ := fun i => potential Y π i.val)
    (fun _ _ => c.nonneg _ _) (fun _ _ h => arc_cost H h)
  rw [show price (restrictCost (component x v) (toll Y)) (interior (component x v) x) =
    componentMass x Y v - fee hx Y v by rw [mass_eq hx H,add_sub_cancel_right]] at ha hb hc
  unfold tails heads forward
  refine ⟨fun i => ?_,?_,?_,?_⟩
  · linarith [ha i]
  · linarith
  · linarith
  · rw [inner_eq hx H]
    linarith

theorem path_value (H : System (terminals s t) (arcCost c) x Y π) :
    (∑ A, Y A) - (π t - π s) = price c.cost x := by
  have he := H.total
  rw [arc_price,value] at he
  simp only [terminals,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,ite_true] at he
  linarith

/-- Lemma 16. The sum ranges over one representative of each component.
The two global inequalities include the one-component case. -/
theorem same_side_bound (hr : Representatives x R) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) (hd : Internal Y d) :
    (∀ v, tails hx d v ≤ componentMass x Y v - fee hx Y v - forward hx d v ∧
      heads hx d v ≤ componentMass x Y v - fee hx Y v - forward hx d v) ∧
    π t - π s ≤ (∑ v ∈ R, fee hx Y v) + ∑ v ∈ R, forward hx d v ∧
    ∑ v ∈ R, (tails hx d v + heads hx d v) ≤ 2 * price c.cost x := by
  have h := local_side hx H hd
  refine ⟨fun v => ⟨(h v).2.1,(h v).2.2.1⟩,?_,?_⟩
  · have hs := sum_le_sum (s := R) (fun v _ => (h v).2.2.2)
    rw [mass_sum hr H,sum_add_distrib,sum_add_distrib] at hs
    linarith [path_value H,inner_sum hr hx c]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (inner_sum hr hx c) (by decide : (0 : ℚ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    obtain ⟨_,h₁,h₂,h₃⟩ := h v
    linarith

end ATSP.Path
