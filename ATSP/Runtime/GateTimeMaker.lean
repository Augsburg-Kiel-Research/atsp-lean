/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeWinner

/-! # Instantiating both factories of the retained tour algorithm -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 820000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled Prices.Compact

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {S : ∀ u, Finset (Fin (n u))} {r : ∀ u, Fin (n u)}
    {L : ∀ u, List (Fin (n u))} {full : ∀ u i, i ∈ L u}
    {gen : ∀ u, Pivot.Generator (Fin (n u))} {c : ∀ u, DirectedMetric (Fin (n u))}
    {t : ∀ u, Retain.Plan (gen u) BoxLP.standard (r u) (L u) (full u) (c u) (S u)}
    {q : Ω → Scale.Test}

theorem anchor_time (hr : Runs e (fun u => (r u).val)) : HasVertices e (fun u => {r u}) :=
  HasSet.insert (i := r) HasSet.empty hr

theorem optimum_time (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hx : HasGraph e (fun u => (t u).a.1)) :
    Runs e (fun u => (t u).optimum) :=
  (Pricing.total_time hx.fst hc hx.snd).congr fun _ =>
    (Pricing.total_eq _ _).trans (Prices.arc_price _ _)

theorem endpoint_time (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hx : HasGraph e (fun u => (t u).a.1))
    (hg : HasRecords e (fun u => (t u).G)) (hf : FeesTime e (fun u => (t u).fees)) :
    Runs e (fun u => (t u).endpoint (t u).optimum) :=
  winner_time hx hg hf (optimum_time (t := t) hc hx)

theorem forward_time
    (hx : HasGraph e (fun u => (t u).a.1)) (hp : HasHeights e (fun u => (t u).a.2))
    (hr : Runs e (fun u => (r u).val)) (ho : Reach.HasOrder e L)
    (hg : HasRecords e (fun u => (t u).G)) (hf : FeesTime e (fun u => (t u).fees))
    (hq : Runs e q) (hq' : ∀ u, q u ∈ Scale.tests (thresholds (t u).G)) :
    Runs e (fun u => package ((t u).maker.forward (Local.valid_pattern (hq' u)))) := by
  have h := pattern_time (thresholds_time hx hg) hq
  exact from_records (r := fun u i Q => (t u).fees i Q false) full
    (fun u => Local.valid_pattern (hq' u)) (fun u => (t u).valid.sys)
    (fun u => (t u).forward_rates) hx hp (anchor_time hr) ho hg h hq.fst
    ((Runs.const 1).div hq.fst) (hf id false (Runs.input e) h)

theorem backward_time
    (hx : HasGraph e (fun u => (t u).a.1)) (hp : HasHeights e (fun u => (t u).a.2))
    (hr : Runs e (fun u => (r u).val)) (ho : Reach.HasOrder e L)
    (hg : HasRecords e (fun u => (t u).G)) (hf : FeesTime e (fun u => (t u).fees))
    (hq : Runs e q) (hq' : ∀ u, q u ∈ Scale.tests (thresholds (t u).G)) :
    Runs e (fun u => package ((t u).maker.backward ((t u).back_pattern (hq' u)))) := by
  have h := pattern_time (thresholds_time hx hg) hq
  exact from_records (r := fun u i Q => (t u).fees i Q true) full
    (fun u => (t u).back_pattern (hq' u))
    (fun u => Local.reverse_system (t u).valid.sys (t u).G.feasible)
    (fun u => (t u).backward_rates) (EulerPaths.transpose_time hx) hp
    (anchor_time hr) ho (reverse_time hx hg) h hq.fst
    ((Runs.const 1).div hq.fst) (hf id true (Runs.input e) h)

end ATSP.Runtime.GateTape
