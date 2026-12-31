/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlanBinary
public import ATSP.Runtime.ReturnTimeAtTest
public import ATSP.Runtime.ReturnTimeDouble
public import ATSP.Runtime.ReturnTimeScaled

/-! # The binary path algorithms

The path LP comparison needs no accuracy parameter. The second machine
starts with that path and improves it twice at a fixed tolerance. It
writes a single list meeting both guarantees.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine Cslib.Algorithms.Lean.TSP

theorem sharp : SharpTime :=
  Instance.sharp_time (Instance.scaled_time atTest_time) (Instance.joined_time atTest_time)

theorem binary_sharp :
    MetricTape.Binary (fun u : Distinct => MetricTape.path u.val.2.2 u.val.2.1.1 u.val.2.1.2)
      (fun u => MetricTape.answer (Return.solve u.val.2.2 u.property)) :=
  MetricTape.path_time (n := fun u : Distinct => u.val.1) (c := fun u => u.val.2.2)
    (s := fun u => u.val.2.1.1) (t := fun u => u.val.2.1.2)
    (l := fun u => Return.solve u.val.2.2 u.property) sharp

theorem binary_path {ε : ℚ} (he : 0 < ε) :
    MetricTape.Binary (fun u : DP.PathCase => MetricTape.path u.2.2 u.2.1.1 u.2.1.2)
      (fun u => MetricTape.answer (jointPath PlanTime.tour ε u)) ∧
    ∀ u : DP.PathCase, u.2.1.1 ≠ u.2.1.2 →
      let l := jointPath PlanTime.tour ε u
      Reduction.Guarantee u.2.2 u.2.1.1 u.2.1.2 (5.664071 + ε) l ∧
      Path.Ratio u.2.2 u.2.1.1 u.2.1.2 l ∧
      ∀ x, RealLP.PathFeasible u.2.1.1 u.2.1.2 x →
        ((walkCost u.2.2.cost u.2.1.1 l u.2.1.2 : ℚ) : ℝ) ≤ 8.995130 * RealLP.price u.2.2 x :=
  ⟨binary_joint PlanTime.tour_time sharp ε, joint_spec PlanTime.tour_approx he⟩

end ATSP.Runtime.ReturnTime
