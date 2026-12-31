/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlanSelection
public import ATSP.Runtime.EulerCircuit

/-! # The ordered circuit compiler realizes the required machine -/

set_option synthInstance.maxSize 16384
@[expose] public section
namespace ATSP.Runtime.PlanTime

theorem circuit_time : CircuitTime := by
  constructor
  intro Ω R inst e n l B D x p w G s t Q r P L seed root start
    full bound scale hl hx hp hg hs ha hr hu hw
  exact Ordered.Package.run_time (P := P) (G := G) (p := p) (B := B) (root := root)
    (start := start) full bound scale hl hx hp hg hs ha hr hu hw

end ATSP.Runtime.PlanTime
