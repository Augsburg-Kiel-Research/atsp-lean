/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeFees

/-! # The binary scale and local plan machines for the actual tour algorithm

Starting with the two sets of deletion records, we compute the winning
endpoint and both sets of local plans. This includes the full signed
trial reconstruction at special nodes and uses no tariff oracle.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled Prices.Compact Rank

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {S : ∀ u, Finset (Fin (n u))} {r : ∀ u, Fin (n u)}
    {L : ∀ u, List (Fin (n u))} {full : ∀ u i, i ∈ L u}
    {c : ∀ u, DirectedMetric (Fin (n u))}
    {t : ∀ u, Retain.Plan (Pivot.generate (BoxLP.solver BoxLP.standard))
      BoxLP.standard (r u) (L u) (full u) (c u) (S u)}
    {q : Ω → Scale.Test}

attribute [local irreducible] Pivot.generate Retain.tourPlan Retain.Plan.maker

structure HasGates (e : Ω → R) {n : Ω → ℕ} {S : ∀ u, Finset (Fin (n u))} {r : ∀ u, Fin (n u)}
    {L : ∀ u, List (Fin (n u))} {full : ∀ u i, i ∈ L u}
    {gen : ∀ u, Pivot.Generator (Fin (n u))} {c : ∀ u, DirectedMetric (Fin (n u))}
    (t : ∀ u, Retain.Plan (gen u) BoxLP.standard (r u) (L u) (full u) (c u) (S u)) : Prop where
  endpoint : Runs e (fun u => (t u).endpoint (t u).optimum)
  forward : Runs e (fun u => package ((t u).maker.forward
    (Local.valid_pattern ((t u).minimal (t u).optimum).1)))
  backward : Runs e (fun u => package ((t u).maker.backward
    ((t u).back_pattern ((t u).minimal (t u).optimum).1)))

theorem generated_gates (hc : Runs e (fun u => MetricTape.entries (c u)))
    (ht : ∀ u, (t u).Good)
    (hx : HasGraph e (fun u => (t u).a.1)) (hp : HasHeights e (fun u => (t u).a.2))
    (hr : Runs e (fun u => (r u).val)) (ho : Reach.HasOrder e L)
    (hf : HasRecords e (fun u => (t u).F)) (hg : HasRecords e (fun u => (t u).G)) :
    HasGates e t := by
  have hh : FeesTime e (fun u => (t u).fees) := fees_time (t := t) ht hx hp hr ho hf hg
  have he := endpoint_time (t := t) hc hx hg hh
  have hq := fun u => ((t u).minimal (t u).optimum).1
  exact ⟨he,forward_time (t := t) hx hp hr ho hg hh he.fst hq,
    backward_time (t := t) hx hp hr ho hg hh he.fst hq⟩

theorem tour_gates (full : ∀ u i, i ∈ L u) (hs : ∀ u, (S u).Nonempty)
    (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) (ho : Reach.HasOrder e L) :
    let T := fun u => Retain.tourPlan BoxLP.standard (r u) (full u) (c u) (hs u)
    HasGraph e (fun u => (T u).a.1) → HasHeights e (fun u => (T u).a.2) →
    HasRecords e (fun u => (T u).F) → HasRecords e (fun u => (T u).G) →
    HasGates e T := by
  intro T hx hp hf hg
  exact generated_gates (t := T) hc
    (fun u => Retain.tourPlan_good BoxLP.standard (r u) (full u) (c u) (hs u)) hx hp hr ho hf hg

end ATSP.Runtime.GateTape
