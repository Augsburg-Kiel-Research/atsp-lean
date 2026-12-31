/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeScheduleRun
public import ATSP.Runtime.ReturnTimeCoefficient

/-! # Computing the winning test before regional construction -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact Deletion

/-- The uniform endpoint step, shared by ordinary and short schedules. -/
def EndpointTime : Prop :=
  ∀ {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {D : ∀ u, Finset (Fin (n u))} {c : ∀ u, DirectedMetric (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}
    {w : ∀ u, Fin (l u) → Node (subdivide (s u) (t u) (x u))
      (Return.markedPrice (x u) (D u) (p u) (s u) (t u))}
    {G : ∀ u, Control (w u) (seed (P u))} {g : ∀ u, Fin (l u) → Local.Lines}
    {q : Ω → Scale.Test} {o : Ω → Bool} {μ b : ℚ}
    (_ : Core e x p s t) (_ : HasVertices e D) (_ : Ready e P)
    (rep : ∀ u, Representatives (x u) (D u))
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π)
    (_ : ∀ u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ))
    (rates : ∀ u i, Local.GenericPriced (G u) i (g u i))
    (hq : ∀ u, q u ∈ Scale.tests (Local.thresholds (G u)))
    (hb : ∀ u, (q u).1 * Return.coefficient (finOrder (n u)).full (routing H u) (D u) +
        (∑ i, Local.evaluate (g u i) (Local.thresholds (G u)) (q u) (o u)) ≤
      μ * Return.coefficient (finOrder (n u)).full (routing H u) (D u) +
        b * unpaidTotal (P u) (Compact.prices (p u) {s u,t u}))
    (_ : OptionTape.HasGraph e (fun u => subdivide (s u) (t u) (x u)))
    (_ : OptionTape.HasRecords e G) (_ : GateTape.FeesTime e g)
    (_ : Runs e q) (_ : Runs e o),
    Reach.HasOrder e (fun u => Return.Paid.path (orderOf rep feas u)
      (metricOf x (fun u => (H u).nonneg) u) (rep u)
      (Return.atTest (P := P u) (μ := μ) (b := b) (T := routing H u)
        (full := (finOrder (n u)).full) (Return.localSolver (finOrder (n u)).full)
        (Return.markedPrice_eq (x u) (D u) (p u) (s u) (t u)) (rep u) (H u)
        (rates u) (hq u) (o u) (hb u)))

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {D : ∀ u, Finset (Fin (n u))} {c : ∀ u, DirectedMetric (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}
    {w : ∀ u, Fin (l u) → Node (subdivide (s u) (t u) (x u))
      (Return.markedPrice (x u) (D u) (p u) (s u) (t u))}
    {G : ∀ u, Control (w u) (seed (P u))} {g : ∀ u, Fin (l u) → Local.Lines}
    {q : Ω → Scale.Test} {o : Ω → Bool} {μ b : ℚ}

theorem chooseTest_time (endpoints : EndpointTime)
    (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (rep : ∀u, Representatives (x u) (D u))
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π)
    (bound : ∀ u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ))
    (rates : ∀u i, Local.GenericPriced (G u) i (g u i))
    (ok : ∀u, ∃ q ∈ Scale.tests (Local.thresholds (G u)), ∃ o,
      q.1 * Return.coefficient (finOrder (n u)).full (routing H u) (D u) +
        (∑ i, Local.evaluate (g u i) (Local.thresholds (G u)) q o) ≤
      μ * Return.coefficient (finOrder (n u)).full (routing H u) (D u) +
        b * unpaidTotal (P u) (Compact.prices (p u) {s u,t u}))
    (hg : OptionTape.HasRecords e G) (hf : GateTape.FeesTime e g) :
    Reach.HasOrder e (fun u => Return.Paid.path (orderOf rep feas u)
      (metricOf x (fun u => (H u).nonneg) u) (rep u)
      (Return.chooseTest (P := P u) (μ := μ) (b := b) (T := routing H u)
        (full := (finOrder (n u)).full) (Return.localSolver (finOrder (n u)).full)
        (Return.markedPrice_eq (x u) (D u) (p u) (s u) (t u)) (rep u) (H u)
        (rates u) (ok u))) := by
  let Q := fun u => Local.thresholds (G u)
  let K := fun u => Return.coefficient (finOrder (n u)).full (routing H u) (D u)
  let score := fun u (q : Scale.Test) o =>
    q.1 * K u + ∑ i, Local.evaluate (g u i) (Q u) q o
  let w := fun u => Scale.search (Q u) (score u)
  have spec := fun u => Scale.search_spec (Q u) (score u)
  have hh : Runs e w := GateTape.search_time
    (OptionTape.thresholds_time z.subdivision hg) hf (z.coefficient_time H hd feas)
  have hb : ∀u, score u (w u).1 (w u).2 ≤
      μ * K u + b * unpaidTotal (P u) (Compact.prices (p u) {s u,t u}) := by
    intro u
    obtain ⟨q,hq,o,le⟩ := ok u
    exact ((spec u).2 q hq o).trans le
  exact endpoints (q := fun u => (w u).1) (o := fun u => (w u).2) (μ := μ) (b := b)
    z hd hp rep H bound rates (fun u => (spec u).1) hb z.subdivision hg hf hh.fst hh.snd

end ATSP.Runtime.ReturnTime
