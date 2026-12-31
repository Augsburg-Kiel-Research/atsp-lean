/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeMaker
public import ATSP.Runtime.PivotPicker

/-! # Exact coefficients of an ordinary or special tariff at a common low pattern -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R}
    {L W d y a b r h x z t : Ω → ℚ} {Q : Ω → Finset ℚ} {active : Ω → Bool}

theorem low_at_time (hy : Runs e y) (hq : HasSet e (fun _ => number) Q) :
    Runs e (fun u => decide (lowAt (y u) (Q u))) :=
  (hy.equal (.const 0)).disj (hq.mem (i := fun u => 1 / y u) ((Runs.const 1).div hy))

theorem usual_time (hw : Runs e W) (hl : Runs e L) (hd : Runs e d) (hy : Runs e y)
    (hq : HasSet e (fun _ => number) Q) (ha : Runs e active) :
    Runs e (fun u => usual (W u) (L u) (d u) (y u) (Q u) (active u)) :=
  (hw.add ((Runs.const 2).mul hl)).pair ((ha.test.conj (low_at_time hy hq)).branch
    (((Runs.const 2).mul hd).mul hl) (.const 0))

theorem quoted_time (hl : Runs e L) (hw : Runs e W) (hd : Runs e d) (hy : Runs e y)
    (ha : Runs e a) (hb : Runs e b) (hr : Runs e r) (hh : Runs e h)
    (hx : Runs e x) (hz : Runs e z) (ht : Runs e t)
    (hq : HasSet e (fun _ => number) Q) (o : Bool) :
    Runs e (fun u => quoted (L u) (W u) (d u) (y u) (a u) (b u) (r u) (h u)
      (x u) (z u) (t u) (Q u) o) := by
  have base := hw.add (((Runs.const 2).sub ha).sub hb)
  cases o
  · exact (low_at_time hy hq).branch
      ((hl.mul ((base.sub hz).sub ht)).pair ((hl.mul hd).mul (((Runs.const 2).sub hx).add ht)))
      ((hl.mul (base.sub hh)).pair (.const 0))
  · exact (hl.mul (base.sub hr)).pair (.const 0)

end ATSP.Runtime.GateTape
