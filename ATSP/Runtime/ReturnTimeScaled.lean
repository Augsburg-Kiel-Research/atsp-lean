/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWinner
public import ATSP.Runtime.ReturnTimeAdjusted
public import ATSP.Runtime.ReturnTimeSharp
public import ATSP.Runtime.OptionFees

/-! # The complete short branch of the path algorithm -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 320000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Return Deletion
open Prices.Compact (Point)

section
variable {n : ℕ} {s t : Fin n} {x : Amount (Fin n)} {p : Point (Fin n)}
    {D : Finset (Fin n)} {c : DirectedMetric (Fin n)} {feas : PathFeasible s t x}
    (P : ReturnPlan feas D) (rep : Representatives x D)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) p.π)

theorem scaledPrices : ∀i, Local.GenericPriced (corrected P H) i (scaledFees P H i) :=
  (short_rates (corrected P H) (enlarged_full (finOrder n).full)
    (marked_active (finOrder n).full x D p s t) (markedEdge_price x D p s t)
    (marked_system feas H D) (Optimize.adjusted_spec (correct standard) (scaledRun P H).F).2.1
    (carried P H) (le_refl 0)).1

include rep in
theorem scaledBound (T : Path.Table x (Compact.prices p {s,t})) :
    ∃ q ∈ Scale.tests (Local.thresholds (corrected P H)), ∃ o,
      q.1 * coefficient (finOrder n).full T D +
        (∑ i, Local.evaluate (scaledFees P H i) (Local.thresholds (corrected P H)) q o) ≤
      2.00391259 * coefficient (finOrder n).full T D + 3.807 * unpaidTotal P (Compact.prices p {s,t}) := by
  have nn : 0 ≤ coefficient (finOrder n).full T D := by
    rw [coefficient_eq]
    exact Rooted.slope_nn feas T (metrics_spec (finOrder n).full _ H.nonneg) H.nonneg
  have hu : (∑ A, markedPrice x D p s t A) - paid (markedPrice x D p s t) (seed P) =
      unpaidTotal P (Compact.prices p {s,t}) := by
    rw [markedPrice_eq]
    exact unpaid_eq rep P H
  rw [← hu]
  exact (short_rates (corrected P H) (enlarged_full (finOrder n).full)
    (marked_active (finOrder n).full x D p s t) (markedEdge_price x D p s t)
    (marked_system feas H D) (Optimize.adjusted_spec (correct standard) (scaledRun P H).F).2.1
    (carried P H) nn).2

private def scaledAt (T : Path.Table x (Compact.prices p {s,t})) (o : BoxLP.Order (Fin n)) :
    Paid (finOrder n).full T P 2.00391259 3.807 := by
  let full := (finOrder n).full
  letI : BoxLP.Order (Fin n) := o
  have sys := marked_system feas H D
  have ha := marked_active full x D p s t
  have he := markedEdge_price x D p s t
  have feasible := subdivide_feasible feas
  let rule := shortRule (enlarged_full full) ha he (BoxLP.correct BoxLP.standard) sys feasible none
  let r := Schedule.run ha (BoxLP.correct BoxLP.standard) sys feasible (enlarged_full full) rule (seed_nonempty P)
  let F := Optimize.adjusted (BoxLP.solver BoxLP.standard) (BoxLP.correct BoxLP.standard) r.F
  have spec := Optimize.adjusted_spec (BoxLP.correct BoxLP.standard) r.F
  let saved (i) : Saved (r.f i) (F.lower i) (Local.Clear F i) :=
    (r.saved i).replace ((and_iff_right rfl).trans (spec.2.2.1 i))
      (fun hc => spec.2.2.2 i hc.2)
  have nn : 0 ≤ coefficient full T D := by
    rw [coefficient_eq]
    exact Rooted.slope_nn feas T (metrics_spec full _ H.nonneg) H.nonneg
  have rates := short_rates F (enlarged_full full) ha he sys spec.2.1 saved nn
  refine chooseTest (localSolver full) (markedPrice_eq x D p s t) rep H rates.1 ?_
  have hu : (∑ A, markedPrice x D p s t A) - paid (markedPrice x D p s t) (seed P) =
      unpaidTotal P (Compact.prices p {s,t}) := by
    rw [markedPrice_eq]
    exact unpaid_eq rep P H
  rw [← hu]
  exact rates.2

theorem paidScaled_eq (T : Path.Table x (Compact.prices p {s,t})) :
    paidScaled (finOrder n).full T P rep H (metrics_spec (finOrder n).full _ H.nonneg) =
      chooseTest (P := P) (μ := 2.00391259) (b := 3.807) (T := T) (full := (finOrder n).full)
        (localSolver (finOrder n).full) (markedPrice_eq x D p s t) rep H
        (scaledPrices P H) (scaledBound P rep H T) :=
  congrArg (scaledAt P rep H T) (order_eq n)

end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀u, Fin (n u)} {x : ∀u, Amount (Fin (n u))}
    {p : ∀u, Point (Fin (n u))} {D : ∀u, Finset (Fin (n u))}
    {c : ∀u, DirectedMetric (Fin (n u))} {feas : ∀u, PathFeasible (s u) (t u) (x u)}
    {P : ∀u, ReturnPlan (feas u) (D u)}

theorem Core.scaledFees_time (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π) :
    GateTape.FeesTime e (fun u => scaledFees (P u) (H u)) := by
  let full := fun u => (finOrder (n u)).full
  let ha := fun u => marked_active (full u) (x u) (D u) (p u) (s u) (t u)
  let he := fun u => markedEdge_price (x u) (D u) (p u) (s u) (t u)
  let sys := fun u => marked_system (feas u) (H u) (D u)
  have h : GateTape.FeesTime e (fun u => scaledFees (P u) (H u)) :=
    OptionTape.short_fees_time (z := fun u => scaledRun (P u) (H u))
    (fun u => enlarged_full (full u)) (extended_time z.graph.fst) z.subdivision (z.shoreList hd)
    (z.marks hd) (fun u => marks_toll (x u) (D u) (p u) (s u) (t u))
    (fun u => OptionTape.ShortPick.faithful_run (enlarged_full (full u)) (ha u)
      (marks_price (x u) (D u) (p u) (s u) (t u)) (he u) (sys u) (subdivide_feasible (feas u))
      (seed_nonempty (P u))) (z.scaledRun_time hd hp H) (z.corrected_time hd hp H)
  exact @h

theorem scaled_time (endpoints : EndpointTime)
    (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (rep : ∀u, Representatives (x u) (D u))
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π)
    (bound : ∀u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ)) :
    Reach.HasOrder e (fun u => Return.Paid.path (orderOf rep feas u)
      (metricOf x (fun u => (H u).nonneg) u) (rep u)
      (paidScaled (finOrder (n u)).full (routing H u) (P u) (rep u) (H u)
        (metrics_spec (finOrder (n u)).full _ (H u).nonneg))) := by
  have h := chooseTest_time (μ := 2.00391259) (b := 3.807) endpoints z hd hp rep H bound
    (fun u => scaledPrices (P u) (H u))
    (fun u => scaledBound (P u) (rep u) (H u) (routing H u))
    (z.corrected_time hd hp H) (z.scaledFees_time hd hp H)
  apply h.congr
  intro u
  exact congrArg (fun a =>
    (Paid.path (orderOf rep feas u) (metricOf x (fun u => (H u).nonneg) u) (rep u) a).map
      (vertex (n u))) (paidScaled_eq (P u) (rep u) (H u) (routing H u)).symm

theorem Instance.scaled_time (endpoints : EndpointTime) :
    Reach.HasOrder data (fun u => scaledPath (plans u)) :=
  ReturnTime.scaled_time endpoints core components scaled representatives system
    (fun u => (solved u).1.bounded)

end ATSP.Runtime.ReturnTime
