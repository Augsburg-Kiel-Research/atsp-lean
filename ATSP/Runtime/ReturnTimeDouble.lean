/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWinner
public import ATSP.Runtime.ReturnTimeSharp

/-! # The complete ordinary branch of the path algorithm -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 240000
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

def ordinaryFees :=
  ordinaryRates (enlarged (List.finRange n)) (markedEdge x D p s t) (ordinaryRun P H).F

theorem ordinaryPrices : ∀i, Local.GenericPriced (ordinaryRun P H).F i (ordinaryFees P H i) :=
  (double_rates (enlarged_full (finOrder n).full) (markedEdge_price x D p s t)
    (marked_system feas H D).nonneg (ordinaryRun P H).F (fun i => ((ordinaryRun P H).saved i).down)).1

include rep in
theorem ordinaryBound (T : Path.Table x (Compact.prices p {s,t})) :
    ∃ q ∈ Scale.tests (Local.thresholds (ordinaryRun P H).F), ∃ o,
      q.1 * coefficient (finOrder n).full T D +
        (∑ i, Local.evaluate (ordinaryFees P H i) (Local.thresholds (ordinaryRun P H).F) q o) ≤
      2 * coefficient (finOrder n).full T D + 4 * unpaidTotal P (Compact.prices p {s,t}) := by
  obtain ⟨o,le⟩ := (double_rates (enlarged_full (finOrder n).full) (markedEdge_price x D p s t)
    (marked_system feas H D).nonneg (ordinaryRun P H).F (fun i => ((ordinaryRun P H).saved i).down)).2
  have hu : (∑ A, markedPrice x D p s t A) - paid (markedPrice x D p s t) (seed P) =
      unpaidTotal P (Compact.prices p {s,t}) := by
    rw [markedPrice_eq]
    exact unpaid_eq rep P H
  rw [hu] at le
  exact ⟨(2,false),by simp [Scale.tests],o,add_le_add le_rfl le⟩

private def ordinaryAt (T : Path.Table x (Compact.prices p {s,t})) (o : BoxLP.Order (Fin n)) :
    Paid (finOrder n).full T P 2 4 := by
  let full := (finOrder n).full
  letI : BoxLP.Order (Fin n) := o
  have sys := marked_system feas H D
  have ha := marked_active full x D p s t
  have he := markedEdge_price x D p s t
  let rule := ordinaryRule (enlarged_full full) ha he sys none
  let r := Schedule.run ha (BoxLP.correct BoxLP.standard) sys (subdivide_feasible feas)
    (enlarged_full full) rule (seed_nonempty P)
  have rates := double_rates (enlarged_full full) he sys.nonneg r.F (fun i => (r.saved i).down)
  refine chooseTest (localSolver full) (markedPrice_eq x D p s t) rep H rates.1 ?_
  obtain ⟨o,le⟩ := rates.2
  have hu : (∑ A, markedPrice x D p s t A) - paid (markedPrice x D p s t) (seed P) =
      unpaidTotal P (Compact.prices p {s,t}) := by
    rw [markedPrice_eq]
    exact unpaid_eq rep P H
  rw [hu] at le
  exact ⟨(2,false),by simp [Scale.tests],o,add_le_add le_rfl le⟩

theorem double_eq (T : Path.Table x (Compact.prices p {s,t})) :
    double (finOrder n).full T P rep H =
      chooseTest (P := P) (μ := 2) (b := 4) (T := T) (full := (finOrder n).full)
        (localSolver (finOrder n).full) (markedPrice_eq x D p s t) rep H
        (ordinaryPrices P H) (ordinaryBound P rep H T) :=
  congrArg (ordinaryAt P rep H T) (order_eq n)

end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀u, Fin (n u)} {x : ∀u, Amount (Fin (n u))}
    {p : ∀u, Point (Fin (n u))} {D : ∀u, Finset (Fin (n u))}
    {c : ∀u, DirectedMetric (Fin (n u))} {feas : ∀u, PathFeasible (s u) (t u) (x u)}
    {P : ∀u, ReturnPlan (feas u) (D u)}

theorem double_time (endpoints : EndpointTime)
    (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (rep : ∀u, Representatives (x u) (D u))
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π)
    (bound : ∀u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ)) :
    Reach.HasOrder e (fun u => Return.Paid.path (orderOf rep feas u)
      (metricOf x (fun u => (H u).nonneg) u) (rep u)
      (double (finOrder (n u)).full (routing H u) (P u) (rep u) (H u))) := by
  have hg := z.ordinaryRun_time hd hp H
  have hf : GateTape.FeesTime e (fun u => ordinaryFees (P u) (H u)) :=
    OptionTape.ordinary_fees_time (extended_time z.graph.fst) z.subdivision (z.marks hd)
      (fun u => marks_toll (x u) (D u) (p u) (s u) (t u)) hg
  have h := chooseTest_time (μ := 2) (b := 4) endpoints z hd hp rep H bound
    (fun u => ordinaryPrices (P u) (H u))
    (fun u => ordinaryBound (P u) (rep u) (H u) (routing H u)) hg hf
  apply h.congr
  intro u
  exact congrArg (fun a =>
    (Paid.path (orderOf rep feas u) (metricOf x (fun u => (H u).nonneg) u) (rep u) a).map
      (vertex (n u))) (double_eq (P u) (rep u) (H u) (routing H u)).symm

theorem Instance.joined_time (endpoints : EndpointTime) :
    Reach.HasOrder data (fun u => joinedPath (plans u)) :=
  double_time endpoints core components joined representatives system (fun u => (solved u).1.bounded)

end ATSP.Runtime.ReturnTime
