/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.LargeTour
public import ATSP.Runtime.AssignmentTour

/-! # The finite-size tour algorithm

Use repeated minimum-cost loopless cycle covers up to 63 vertices.
Above that cutoff the stronger coefficient comes from a selected
closed seed, followed by adaptive deletion and rounding.
-/

set_option synthInstance.maxSize 16384
@[expose] public section
namespace ATSP.Runtime
open Cover

def finiteTour {n : ℕ} (c : DirectedMetric (Fin n)) (r : Fin n) : List (Fin n) :=
  if n < 64 then logarithmicTour (fun i => List.mem_finRange i) c r
  else largeTour BoxLP.standard (fun i => List.mem_finRange i) c r

theorem finiteTour_spec {n : ℕ} (c : DirectedMetric (Fin n)) (r : Fin n) (hn : 2 ≤ n) :
    Guarantee c r (finiteTour c r) (coefficient n) := by
  have full : ∀ i, i ∈ List.finRange n := fun i => List.mem_finRange i
  rw [finiteTour]
  split
  · next h =>
      rw [through_63 hn h]
      simpa using logarithmicTour_spec full c r
  · next h =>
      have hi : 64 ≤ n := le_of_not_gt h
      simpa using largeTour_spec BoxLP.standard full c r (by simpa using hi)

end ATSP.Runtime
