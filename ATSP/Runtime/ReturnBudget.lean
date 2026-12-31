/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnRegional
public import ATSP.Runtime.ReturnPlans
public import ATSP.Path.Selected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The common scale coefficient and the final two-plan comparison

The coefficient of the regional scale includes the optional return
tickets. The minimum is tested on actual shortcut costs after rounding.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices Cslib.Algorithms.Lean.TSP
open ATSP.Prices.Compact (Point)

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {p : Point V}
    {P : ReturnPlan hx R} {μ b : ℚ} {vs : List V} {π : V → ℚ} {c : DirectedMetric V}
    (full : ∀ i, i ∈ vs) (T : Path.Table x (Compact.prices p {s,t}))

def coefficient (R : Finset V) :=
  price (Sparse.edge p {s,t}) x + ∑ v ∈ R, diameter T full v

theorem coefficient_eq (R : Finset V) : coefficient full T R = Rooted.slope T R := by
  rw [coefficient,Sparse.edge_eq,diameter_eq,Rooted.slope,sum_coe_sort R T.diameter]

/-- A single paid ledger. All labels, the optimal integral circulation,
the traversal of each label, and the final shortcut are computed later. -/
structure Paid (full : ∀ i, i ∈ vs) (T : Path.Table x (Compact.prices p {s,t}))
    (P : ReturnPlan hx R) (μ b : ℚ) where
  σ : ℚ
  τ : ℚ
  B : Adjusted P (Compact.prices p {s,t}) σ τ
  low : 2 ≤ σ
  ordered : OrderedData full B
  connected : B.Connected
  bill : σ * coefficient full T R + B.total ≤
    μ * coefficient full T R + b * unpaidTotal P (Compact.prices p {s,t})

variable {T full} (C : Chain hx R) (d : Metrics x) (hr : Representatives x R)

def Paid.path (a : Paid full T P μ b) :=
  compute full C T d hr a.low a.ordered

theorem Paid.path_spec (a : Paid full T P μ b)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π)
    (hd : Internal (Compact.prices p {s,t}) d) :
    Hamiltonian s t (a.path C d hr) ∧ walkCost c.cost s (a.path C d hr) t ≤
      (μ + b) * (∑ A, Compact.prices p {s,t} A) + (μ - 2) * (∑ v ∈ R, T.diameter v) -
        P.saving C (Compact.prices p {s,t}) d (b - 1) - (π t - π s) := by
  have he := a.bill
  rw [coefficient_eq] at he
  have hb := affine_comparison C T d P he
  rw [gateBudget_eq C hr H] at hb
  obtain ⟨ham,cost⟩ := compute_spec full C T d hr a.low a.ordered H hd a.connected
  exact ⟨ham,cost.trans (sub_le_sub hb le_rfl)⟩

namespace Plans

variable (a : Plans c s t)
    (scaled : Paid full a.T a.P 2.00391259 3.807) (double : Paid full a.T a.Q 2 4)

def finish :=
  let u := scaled.path a.order a.d a.reps
  let v := double.path a.order a.d a.reps
  if walkCost c.cost s u t ≤ walkCost c.cost s v t then u else v

theorem finish_spec :
    Hamiltonian s t (a.finish scaled double) ∧ Ratio c s t (a.finish scaled double) := by
  obtain ⟨hu,cu⟩ := scaled.path_spec a.order a.d a.reps a.system a.hd
  obtain ⟨hv,cv⟩ := double.path_spec a.order a.d a.reps a.system a.hd
  refine a.compare hu hv ?_ ?_
  · rw [show (3.807:ℚ) - 1 = 2.807 by norm_num] at cu
    unfold scaledCharge
    linarith only [cu]
  · rw [show (4:ℚ) - 1 = 3 by norm_num] at cv
    unfold doubleCharge
    linarith only [cv]

end Plans
end ATSP.Runtime.Return
