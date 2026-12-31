/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnJoint
public import ATSP.Runtime.SolvePath

/-! # A single computed numbered path with both guarantees -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime
open Cslib.Algorithms.Lean.TSP

variable {n : ℕ} {s t : Fin n} {ε : ℚ}

def numberedJointPath (c : DirectedMetric (Fin n)) (s t : Fin n) (ε : ℚ) :=
  Return.joint c (solveParts BoxLP.standard (fun i => List.mem_finRange i) c) s t ε

theorem numberedJointPath_spec (c : DirectedMetric (Fin n)) (hst : s ≠ t) (he : 0 < ε) :
    let l := numberedJointPath c s t ε
    Reduction.Guarantee c s t (5664071/1000000 + ε) l ∧ Path.Ratio c s t l ∧
      ∀ x, RealLP.PathFeasible s t x →
        ((walkCost c.cost s l t : ℚ) : ℝ) ≤ 8.995130 * RealLP.price c x :=
  Return.joint_spec hst he (solveParts_spec BoxLP.standard (fun i => List.mem_finRange i) c)

end ATSP.Runtime
