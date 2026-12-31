/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeActive
public import ATSP.Runtime.ReturnTimeOrdinary
public import ATSP.Runtime.OptionVisit
public import ATSP.Runtime.ReturnSolve

/-! # Computing the typed schedule records on the subdivided support -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine Prices Deletion Return.Schedule BoxLP

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {B D : ∀u, Finset (V (n u))} {x : ∀u, Amount (V (n u))}
    {y : ∀u, Shore (B u) → ℚ} {A : ∀u, Finset (Finset (V (n u)))}
    {L : ∀u, List (V (n u))} {π : ∀u, V (n u) → ℚ} {c : ∀u, DirectedMetric (V (n u))}
    {K : ∀u, Node (x u) (y u) → Amount (V (n u)) → Prop → Type}
    {pick : ∀u, Rule (K u)} {raw : ∀u, Process.Picker (V (n u))}

theorem schedule_time (hx : HasGraph e x) (ha : HasFamily e A) (hl : HasOrder e L)
    (hk : PickerTime e raw) (hs : HasVertices e D) (full : ∀u i, i ∈ L u)
    (ha' : ∀u, Reach.Active (A u) (y u))
    (h : ∀u, System 0 (arcCost (c u)) (x u) (y u) (π u)) (hx' : ∀u, TourFeasible (x u))
    (hp : ∀u, Projects (pick u) (raw u)) (hs' : ∀u, (D u).Nonempty) :
    HasRecords e (fun u =>
      (run (ha' u) (correct standard) (h u) (hx' u) (full u) (pick u) (hs' u)).F) := by
  apply (run_time hx ha hl full hk hs).congr
  intro u
  exact congrArg (List.map output) (run_eq (ha' u) (correct standard) (h u) (hx' u) (full u) (hp u) (hs' u)).symm

end ATSP.Runtime.OptionTape

namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Return
open Prices.Compact (Point)

theorem order_eq (n : ℕ) : BoxLP.Order.ofList (List.finRange n) (finOrder n).full = finOrder n := by
  unfold BoxLP.Order.ofList finOrder
  congr 1
  exact List.dedup_eq_self.mpr (List.nodup_finRange _)

section
variable {n : ℕ} {s t : Fin n} {x : Amount (Fin n)} {p : Point (Fin n)}
    {D : Finset (Fin n)} {c : DirectedMetric (Fin n)} {feas : PathFeasible s t x}
    (P : ReturnPlan feas D)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) p.π)

def ordinaryRun :=
  let full := (finOrder n).full
  let sys := marked_system feas H D
  let ha := marked_active full x D p s t
  let he := markedEdge_price x D p s t
  let rule := ordinaryRule (enlarged_full full) ha he sys none
  Schedule.run ha (correct standard) sys (subdivide_feasible feas)
    (enlarged_full full) rule (seed_nonempty P)

def scaledRun :=
  let full := (finOrder n).full
  let sys := marked_system feas H D
  let ha := marked_active full x D p s t
  let he := markedEdge_price x D p s t
  let rule := shortRule (enlarged_full full) ha he (correct standard) sys
    (subdivide_feasible feas) none
  Schedule.run ha (correct standard) sys (subdivide_feasible feas)
    (enlarged_full full) rule (seed_nonempty P)

end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀u, Fin (n u)} {x : ∀u, Amount (Fin (n u))}
    {p : ∀u, Point (Fin (n u))} {D : ∀u, Finset (Fin (n u))}
    {c : ∀u, DirectedMetric (Fin (n u))} {feas : ∀u, PathFeasible (s u) (t u) (x u)}
    {P : ∀u, ReturnPlan (feas u) (D u)}

theorem Core.subdivision (z : Core e x p s t) :
    OptionTape.HasGraph e (fun u => subdivide (s u) (t u) (x u)) :=
  subdivide_time z.graph z.start z.stop

theorem Core.ordinaryRun_time (z : Core e x p s t) (hd : HasVertices e D)
    (hp : Ready e P)
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π) :
    OptionTape.HasRecords e (fun u => (ordinaryRun (P u) (H u)).F) := by
  let full := fun u => (finOrder (n u)).full
  let ha := fun u => marked_active (full u) (x u) (D u) (p u) (s u) (t u)
  let he := fun u => markedEdge_price (x u) (D u) (p u) (s u) (t u)
  let sys := fun u => marked_system (feas u) (H u) (D u)
  have ho := extended_time z.graph.fst
  have hk : OptionTape.PickerTime e (fun u => Schedule.ordinary (enlarged (List.finRange (n u)))
      (subdivide (s u) (t u) (x u)) (markedEdge (x u) (D u) (p u) (s u) (t u))
      (markedList (List.finRange (n u)) (x u) (D u) (p u) (s u) (t u)) none) :=
    OptionTape.ordinary_time ho z.subdivision (z.shoreList hd) (z.marks hd)
      (fun u => marks_toll (x u) (D u) (p u) (s u) (t u))
  exact OptionTape.schedule_time z.subdivision (z.active hd) ho hk (seed_time z.graph.fst hd hp)
    (fun u => enlarged_full (full u)) ha sys (fun u => subdivide_feasible (feas u))
    (fun u => Schedule.ordinary_projects (enlarged_full (full u)) (ha u) (he u) (sys u) none)
    (fun u => seed_nonempty (P u))

end ATSP.Runtime.ReturnTime
