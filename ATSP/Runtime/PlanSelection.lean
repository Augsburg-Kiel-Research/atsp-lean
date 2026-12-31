/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlanStages

/-! # Preparing and selecting the winning orientation -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 950000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.PlanTime
open ATSP.Machine Pricing Reach Local GateTape Prices.Compact BoxLP
open Process.Journal (output pick_time PickerTime)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {S : ∀ u, Finset (Fin (n u))} {r : ∀ u, Fin (n u)}
    {c : ∀ u, DirectedMetric (Fin (n u))}
    {t : ∀ u, Retain.Plan (Pivot.generate (solver standard)) standard (r u) (List.finRange (n u))
      (fun i => List.mem_finRange i) (c u) (S u)}

open Deletion Scaled

structure CircuitTime : Prop where
  run : ∀ {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Prices.Compact.Point (Fin (n u))}
    {w : ∀ u, Fin (l u) → Node (x u) (Prices.Compact.prices (p u) (B u))}
    {G : ∀ u, Control (w u) (D u)} {s t : Ω → ℚ} {Q : Ω → Finset ℚ}
    {r : ∀ u, Fin (l u) → Line}
    {P : ∀ u, Ordered.Package (G u) (Q u) (s u) (t u) (r u)}
    {L seed : ∀ u, List (Fin (n u))} {root start : ∀ u, Fin (n u)}
    (full : ∀ u i, i ∈ L u)
    (_bound : ∀ u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ))
    (_scale : ∀ u, s u ≤ 3) (_hl : HasOrder e L) (_hx : HasGraph e x)
    (_hp : Runs e (fun u => ledger (p u) (B u))) (_hg : HasRecords e G)
    (_hs : Runs e s) (_ha : Runs e (fun u => package (P u)))
    (_hr : Runs e (fun u => (root u).val)) (_hu : Runs e (fun u => (start u).val))
    (_hw : HasOrder e seed),
    HasOrder e (fun u => (P u).run (L u) (full u) (Sparse.edge_eq (p u) (B u))
      (root u) (start u) (seed u))

variable {v : ∀ u, Fin (n u)} {l : ∀ u, List (Fin (n u))}
    {q : Ω → Scale.Test} {o : Ω → Bool}

theorem forward (machine : CircuitTime) (a : Prepared e t)
    (hf : FeesTime e (fun u => (t u).fees))
    (hq : Runs e q) (ok : ∀ u, q u ∈ Scale.tests (thresholds (t u).G))
    (hv : Runs e (fun u => (v u).val)) (hl : HasOrder e l) :
    HasOrder e (fun u => ((t u).maker.forward (Local.valid_pattern (ok u))).run
      (List.finRange (n u)) (fun i => List.mem_finRange i) (Sparse.edge_eq (t u).a.2 {r u})
      (r u) (v u) (l u)) := by
  have ho := EulerPaths.fin_order a.hn
  have h := GateTape.forward_time (t := t) a.graph a.prices a.root ho a.corrected hf hq ok
  exact machine.run (P := fun u => (t u).maker.forward (Local.valid_pattern (ok u)))
    (G := fun u => (t u).G) (p := fun u => (t u).a.2) (B := fun u => {r u})
    (root := r) (start := v) (L := fun u => List.finRange (n u))
    (fun _ i => List.mem_finRange i) (fun u => (t u).valid.bounded)
    (fun u => (Scale.mem_tests (ok u)).2.1) ho a.graph
    (a.prices.list (anchor_time (r := r) a.root)) a.corrected hq.fst h a.root hv hl

theorem backward (machine : CircuitTime) (a : Prepared e t)
    (hf : FeesTime e (fun u => (t u).fees))
    (hq : Runs e q) (ok : ∀ u, q u ∈ Scale.tests (thresholds (t u).G))
    (hv : Runs e (fun u => (v u).val)) (hl : HasOrder e l) :
    HasOrder e (fun u => ((t u).maker.backward ((t u).back_pattern (ok u))).run
      (List.finRange (n u)) (fun i => List.mem_finRange i) (Sparse.edge_eq (t u).a.2 {r u})
      (r u) (v u) (l u)) := by
  have ho := EulerPaths.fin_order a.hn
  have h := GateTape.backward_time (t := t) a.graph a.prices a.root ho a.corrected hf hq ok
  exact machine.run (P := fun u => (t u).maker.backward ((t u).back_pattern (ok u)))
    (G := fun u => (t u).back) (p := fun u => (t u).a.2) (B := fun u => {r u})
    (root := r) (start := v) (L := fun u => List.finRange (n u))
    (fun _ i => List.mem_finRange i) (fun u b => (t u).valid.bounded (b.2,b.1))
    (fun u => (Scale.mem_tests (ok u)).2.1) ho (EulerPaths.transpose_time a.graph)
    (a.prices.list (anchor_time (r := r) a.root)) (GateTape.reverse_time a.graph a.corrected)
    hq.fst h a.root hv hl

theorem response (machine : CircuitTime) (a : Prepared e t)
    (hf : FeesTime e (fun u => (t u).fees))
    (hq : Runs e q) (ok : ∀ u, q u ∈ Scale.tests (thresholds (t u).G))
    (ho : Runs e o) (hv : Runs e (fun u => (v u).val)) (hl : HasOrder e l) :
    HasOrder e (fun u => (t u).response (t u).maker (ok u) (o u) (v u) (l u)) := by
  have f := forward (v := v) machine a hf hq ok hv hl
  have h : HasOrder e (fun u => (v u :: l u).reverse.tail) := by
    apply (hv.cons hl).reverse.tail.congr
    intro u
    simp only [vertex,List.map_tail,List.map_reverse,List.map_cons]
    rfl
  have b := backward (v := v) machine a hf hq ok hv h
  apply (ho.test.branch (Scan.reverse b) f).congr
  intro u
  dsimp only [Retain.Plan.response]
  split <;> rfl

theorem seeded_time (machine : CircuitTime) (a : Prepared e t)
    (hf : FeesTime e (fun u => (t u).fees))
    (hv : Runs e (fun u => (v u).val)) (hl : HasOrder e l) :
    HasOrder e (fun u => (t u).seededTour (t u).maker (v u) (l u)) := by
  have h := GateTape.endpoint_time (t := t) a.metric a.graph a.corrected hf
  exact response (v := v) machine a hf h.fst (fun u => ((t u).minimal (t u).optimum).1)
    h.snd hv hl

end ATSP.Runtime.PlanTime
