/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Joining
public import ATSP.Path.Returns
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The gate budget required in the path problem

The remaining network task is isolated in PathRounding. It concerns a
rounded realization on the true vertices with the closing arc omitted.
This file proves the conditional implication to the Hamiltonian path.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Network Cslib.Algorithms.Lean.TSP

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x z : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

theorem toll_value (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) :
    price (toll Y) x = ∑ A, Y A := by
  linarith [path_value H,terminal_tolls H (show Boundary s t x from hx.balance)
    hx.nonneg (fun _ h => h)]

theorem physical_bound (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) {σ : ℚ}
    (hz : ∀ a, z a ≤ σ * x a) :
    price (toll Y) z ≤ σ * ∑ A, Y A := by
  rw [← toll_value hx H,price,price,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm σ]
  exact mul_le_mul_of_nonneg_left (hz _) (toll_nonneg H.nonneg _ _)

noncomputable def gateBudget (C : Chain hx R) (T : Table x Y) (d : Metrics x)
    (P : ReturnPlan hx R) (μ B : ℚ) :=
  μ * price (toll Y) x +
    ∑ v : R, ((P.middle v).tolls Y + payment C d P.middle P.y v +
      (μ - 2) * T.diameter v.val + B * (componentMass x Y v.val - (P.middle v).covers Y))

theorem gateBudget_eq (C : Chain hx R) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x Y π)
    (T : Table x Y) (d : Metrics x) (P : ReturnPlan hx R) (μ B : ℚ) :
    gateBudget C T d P μ B = (μ + B) * (∑ A, Y A) +
      (μ - 2) * (∑ v ∈ R, T.diameter v) - P.saving C Y d (B - 1) := by
  rw [gateBudget,toll_value hx H,ReturnPlan.saving,netSaving,sub_add_cancel]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_coe_sort R T.diameter,sum_coe_sort R (componentMass x Y),mass_sum hr H]
  ring

/-- Charging and connectivity obligations on the rounded network.
The compulsory return and optional return realizations are proved in
Middle.realize and Table.optional respectively. -/
def PathRounding (c : DirectedMetric V) (s t : V) (μ B : ℚ) : Prop :=
  ∀ {x : Amount V} {Y : Shore {s,t} → ℚ} {π : V → ℚ} {R : Finset V}
    {L : Fin 2 → List V} (hx : PathFeasible s t x)
    (C : Chain hx R) (d : Metrics x) (T : Table x Y) (P : ReturnPlan hx R),
    System (terminals s t) (arcCost c) x Y π → Pair x Y L →
    Representatives x R → Internal Y d →
    ∃ z, Joined x z s t R (fun v => (P.middle v).visits) ∧
      price (toll Y) z ≤ gateBudget C T d P μ B

theorem PathRounding.apply {μ B : ℚ} (h : PathRounding c s t μ B)
    {L : Fin 2 → List V} (C : Chain hx R) (d : Metrics x) (T : Table x Y) (P : ReturnPlan hx R)
    (H : System (terminals s t) (arcCost c) x Y π) (pair : Pair x Y L)
    (hr : Representatives x R) (hd : Internal Y d) :
    ∃ ys, Hamiltonian s t ys ∧ walkCost c.cost s ys t ≤ (μ + B) * (∑ A, Y A) +
        (μ - 2) * (∑ v ∈ R, T.diameter v) - P.saving C Y d (B - 1) - (π t - π s) := by
  obtain ⟨z,hz,hb⟩ := h hx C d T P H pair hr hd
  obtain ⟨ys,hy,hc⟩ := hz.path hr hx H
  rw [gateBudget_eq C hr H] at hb
  exact ⟨ys,hy,hc.trans (sub_le_sub hb le_rfl)⟩

/-- Conditional path approximation, including shortcutting. The two
network rounding properties are explicit inputs to this implication. -/
theorem path_of_rounding (c : DirectedMetric V) (hst : s ≠ t)
    (scaled : PathRounding c s t 2.00391259 3.807) (double : PathRounding c s t 2 4) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ u, PathFeasible s t u →
      walkCost c.cost s ys t ≤ 8.995130 * price c.cost u := by
  obtain ⟨x,hx,_,Y,π,L,R,C,d,T,P,Q,H,pair,hr,hd,hcost⟩ := path_plans c hst
  obtain ⟨a,ha,ca⟩ := scaled.apply C d T P H pair hr hd
  obtain ⟨b,hb,cb⟩ := double.apply C d T Q H pair hr hd
  have ea : walkCost c.cost s a t ≤ scaledCharge C T d π P := by
    rw [show (3.807:ℚ) - 1 = 2.807 by norm_num] at ca
    unfold scaledCharge
    linarith
  have eb : walkCost c.cost s b t ≤ doubleCharge C Y d π Q := by
    rw [show (4:ℚ) - 1 = 3 by norm_num] at cb
    unfold doubleCharge
    linarith
  rcases le_total (scaledCharge C T d π P) (doubleCharge C Y d π Q) with h|h
  · exact ⟨a,ha,fun u hu => ea.trans ((min_eq_left h).symm.trans_le (hcost u hu))⟩
  · exact ⟨b,hb,fun u hu => eb.trans ((min_eq_right h).symm.trans_le (hcost u hu))⟩

end ATSP.Path
