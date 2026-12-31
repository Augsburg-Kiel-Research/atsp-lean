/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlanTransfer

/-! # Binary polynomial time for the finite tour and the tour-to-path reduction -/

@[expose] public section
namespace ATSP.Runtime.PlanTime

theorem binary_tour :
    MetricTape.Binary (fun x : DP.TourCase => MetricTape.tour x.2.2 x.2.1)
      (fun x => MetricTape.answer (finite x.1 x.2.2 x.2.1)) ∧
    ∀ x : DP.TourCase, 2 ≤ x.1 →
      Cover.Guarantee x.2.2 x.2.1 (finite x.1 x.2.2 x.2.1) (Cover.coefficient x.1) :=
  ⟨binary_of_time finite_time, fun x hn => finiteTour_spec x.2.2 x.2.1 hn⟩

theorem binary_path {ε : ℚ} (he : 0 < ε) :
    MetricTape.Binary (fun x : DP.PathCase => MetricTape.path x.2.2 x.2.1.1 x.2.1.2)
      (fun x => MetricTape.answer (DP.output tour 5.664071 ε x)) ∧
    ∀ x : DP.PathCase, x.2.1.1 ≠ x.2.1.2 →
      Reduction.Guarantee x.2.2 x.2.1.1 x.2.1.2 (5.664071 + ε)
        (DP.output tour 5.664071 ε x) :=
  DP.binary_transfer tour_time tour_approx (by norm_num) he

end ATSP.Runtime.PlanTime
