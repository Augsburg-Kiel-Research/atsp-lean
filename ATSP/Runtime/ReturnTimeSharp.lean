/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimePlans
public import ATSP.Runtime.OwnerTime
public import ATSP.Runtime.ReturnTimeTransfer

/-! # Reducing the sharp machine to the two rounded return paths -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Return Cslib.Algorithms.Lean.TSP

section
variable {n : ℕ} {s t : Fin n} {c : DirectedMetric (Fin n)} (a : Return.Plans c s t)

def scaledPath := Paid.path a.order a.d a.reps
  (paidScaled (finOrder n).full a.T a.P a.reps a.system a.hd)

def joinedPath := Paid.path a.order a.d a.reps
  (double (finOrder n).full a.T a.Q a.reps a.system)

def result := if walkCost c.cost s (scaledPath a) t ≤ walkCost c.cost s (joinedPath a) t
  then scaledPath a else joinedPath a

theorem solve_eq (hst : s ≠ t) : solve c hst = result (Return.run c hst) := rfl
end

namespace Instance

theorem solve_time (hs : Reach.HasOrder data (fun u => scaledPath (plans u)))
    (hj : Reach.HasOrder data (fun u => joinedPath (plans u))) :
    Runs data (fun u => (Return.solve u.val.c u.property).map Fin.val) := by
  let c := fun u : Instance => u.val.c
  have hc : Runs data (fun u => MetricTape.entries (c u)) := (Runs.input data).snd
  have ha := walkCost_time (l := fun u => scaledPath (plans u))
    core.graph.fst hc core.start core.stop hs
  have hb := walkCost_time (l := fun u => joinedPath (plans u))
    core.graph.fst hc core.start core.stop hj
  apply ((ha.le hb).branch hs hj).congr
  intro u
  refine Eq.trans ?_ (congrArg (fun a => (result a).map Fin.val) (run_eq u).symm)
  unfold result
  split <;> rfl

theorem sharp_time (hs : Reach.HasOrder data (fun u => scaledPath (plans u)))
    (hj : Reach.HasOrder data (fun u => joinedPath (plans u))) : SharpTime := by
  let recd := fun u : Distinct => MetricTape.record u.val.2.2 u.val.2.1.1 u.val.2.1.2
  choose a ha _ using fun u : Distinct => Initial.path standard u.val.2.2 u.property
  let f : Distinct → Instance := fun u =>
    ⟨⟨u.val.1,u.val.2.2,u.val.2.1.1,u.val.2.1.2,a u,ha u⟩,u.property⟩
  have h := Runs.input recd
  have hd : Runs recd (fun u => data (f u)) := (h.fst.pair h.snd.snd).pair h.snd.fst
  exact (solve_time hs hj).base (p := f) hd

end Instance
end ATSP.Runtime.ReturnTime
