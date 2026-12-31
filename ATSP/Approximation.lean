/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Application
public import ATSP.Local.Selection
public import ATSP.Scaled.Seeded
public import ATSP.Reduction.Algorithm
import Mathlib.Tactic.NormNum

/-! # The tour bound and its transfer to prescribed paths

These are the approximation guarantees. The construction of the tour solver
uses choice. The statements make no assertion about the cost of computing it.
-/

@[expose] public section
namespace ATSP
open Finset Cslib.Algorithms.Lean.TSP

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem tour_select : Scaled.TourSelect V :=
  Local.selection Certificate.Tour.Table.Replay.all_excluded

/-- Theorem 1, with both finite-size refinements. -/
theorem finite_tour_bound (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V) :
    ∃ ys, Cover.Guarantee c r ys (Cover.coefficient (Fintype.card V)) :=
  Scaled.finite_tour tour_select c r hn

/-- Theorem 1, including a one-vertex instance. -/
theorem tour_bound (c : DirectedMetric V) (r : V) :
    ∃ ys, Cover.Guarantee c r ys (5664071/1000000) :=
  Scaled.general_tour tour_select c r

noncomputable def subset_tour (c : DirectedMetric V) : Reduction.Solver V :=
  fun U r => Classical.choose (tour_bound (Reduction.onPart c U) r)

omit [Fintype V] in
theorem subset_tour_spec (c : DirectedMetric V) :
    Reduction.SubtourLP c (5664071/1000000) (subset_tour c) :=
  fun U r => Classical.choose_spec (tour_bound (Reduction.onPart c U) r)

noncomputable def prescribed (c : DirectedMetric V) (s t : V) (ε : ℚ) : List V :=
  Reduction.algorithm c (subset_tour c) (5664071/1000000) ε s t (Fintype.equivFin V).symm

/-- Theorem 2. A single output for the fixed instance and accuracy
competes with all spanning paths, also those that repeat vertices. -/
theorem prescribed_bound (c : DirectedMetric V) {s t : V} (hs : s ≠ t)
    {ε : ℚ} (he : 0 < ε) :
    Reduction.Guarantee c s t (5664071/1000000 + ε) (prescribed c s t ε) :=
  Reduction.algorithm_of_lp hs (by norm_num) he (subset_tour_spec c)
    (Fintype.equivFin V).symm.surjective

theorem prescribed_example (c : DirectedMetric V) {s t : V} (hs : s ≠ t) :
    Reduction.Guarantee c s t (5664072/1000000) (prescribed c s t (1/1000000)) := by
  rw [show (5664072:ℚ)/1000000 = 5664071/1000000 + 1/1000000 by norm_num]
  exact prescribed_bound c hs (by norm_num)

end ATSP
