/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPTransfer
public import ATSP.Reduction.LPOracle
public import ATSP.Runtime.MetricRuns

/-! # The binary tour-to-path reduction for each fixed positive tolerance

The dimension and both endpoints are supplied in binary and every directed
cost uses CSLib's binary rational code. No subset, metric restriction,
oracle output, or intermediate path is part of the input. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

open Cslib.Algorithms.Lean.TSP

abbrev PathCase := (n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)
abbrev TourCase := (n : ℕ) × Fin n × DirectedMetric (Fin n)

def output (tour : Tours) (α ε : ℚ) (x : PathCase) :=
  solve tour α ε x.2.2 x.2.1.1 x.2.1.2

theorem tour_time_iff (tour : Tours) :
    TourTime tour ↔ Runs (fun x : TourCase => MetricTape.tourRecord x.2.2 x.2.1)
      (fun x => (tour x.1 x.2.2 x.2.1).map Fin.val) := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,fun x => he _ _ _⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,fun n c s => he ⟨n,s,c⟩⟩

theorem from_lp {tour : Tours} {α : ℚ}
    (ho : ∀ (m : ℕ) (c : DirectedMetric (Fin m)) (s : Fin m),
      Hamiltonian s s (tour m c s) ∧ ∀ x, TourFeasible x →
        walkCost c.cost s (tour m c s) s ≤ α * price c.cost x) :
    TourApprox α tour :=
  fun m c s => ⟨(ho m c s).1,fun _ h => lp_to_tour (ho m c s).2 h.1⟩

theorem binary_transfer {tour : Tours} {α ε : ℚ} (ht : TourTime tour)
    (ho : TourApprox α tour) (ha : 1 ≤ α) (he : 0 < ε) :
    MetricTape.Binary (fun x : PathCase => MetricTape.path x.2.2 x.2.1.1 x.2.1.2)
      (fun x => MetricTape.answer (output tour α ε x)) ∧
    ∀ x : PathCase, x.2.1.1 ≠ x.2.1.2 →
      Guarantee x.2.2 x.2.1.1 x.2.1.2 (α+ε) (output tour α ε x) := by
  have h := Runs.input (fun x : PathCase => MetricTape.record x.2.2 x.2.1.1 x.2.1.2)
  exact ⟨MetricTape.path_time (Ω := PathCase) (n := fun x => x.1) (c := fun x => x.2.2)
    (s := fun x => x.2.1.1) (t := fun x => x.2.1.2) (l := output tour α ε)
    (solve_time ht ho ha he h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd),
    fun x hs => solve_spec ho ha he x.2.2 hs⟩

end ATSP.Runtime.DP
