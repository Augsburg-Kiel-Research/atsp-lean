/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeScheduleRun
public import ATSP.Runtime.OptionPickerProject
public import ATSP.Runtime.OptionAdjust

/-! # The short schedule and its adjusted split records -/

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
    (P : ReturnPlan feas D)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) p.π)

def corrected := Optimize.adjusted (solver standard) (correct standard) (scaledRun P H).F

def carried (i : Fin (scaledRun P H).n) :
    Saved ((scaledRun P H).f i) ((corrected P H).lower i) (Local.Clear (corrected P H) i) :=
  let spec := Optimize.adjusted_spec (correct standard) (scaledRun P H).F
  ((scaledRun P H).saved i).replace ((and_iff_right rfl).trans (spec.2.2.1 i))
    (fun hc => spec.2.2.2 i hc.2)

def scaledFees := fun i =>
  shortRates (corrected P H) (enlarged (List.finRange n))
    (markedList (List.finRange n) x D p s t).toFinset (markedEdge x D p s t) i (carried P H i)

end

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀u, Fin (n u)} {x : ∀u, Amount (Fin (n u))}
    {p : ∀u, Point (Fin (n u))} {D : ∀u, Finset (Fin (n u))}
    {c : ∀u, DirectedMetric (Fin (n u))} {feas : ∀u, PathFeasible (s u) (t u) (x u)}
    {P : ∀u, ReturnPlan (feas u) (D u)}

theorem Core.scaledRun_time (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π) :
    OptionTape.HasRecords e (fun u => (scaledRun (P u) (H u)).F) := by
  let full := fun u => (finOrder (n u)).full
  let ha := fun u => marked_active (full u) (x u) (D u) (p u) (s u) (t u)
  let he := fun u => markedEdge_price (x u) (D u) (p u) (s u) (t u)
  let sys := fun u => marked_system (feas u) (H u) (D u)
  have ho := extended_time z.graph.fst
  have hk : OptionTape.PickerTime e (fun u => OptionTape.short (enlarged (List.finRange (n u)))
      (enlarged_full (full u)) (subdivide (s u) (t u) (x u)) (markedEdge (x u) (D u) (p u) (s u) (t u))
      (markedList (List.finRange (n u)) (x u) (D u) (p u) (s u) (t u))
      (ReturnTime.marks (x u) (D u) (p u) (s u) (t u))) :=
    OptionTape.short_time (fun u => enlarged_full (full u)) ho z.subdivision (z.shoreList hd) (z.marks hd)
      (fun u => marks_toll (x u) (D u) (p u) (s u) (t u))
  exact OptionTape.schedule_time z.subdivision (z.active hd) ho hk (seed_time z.graph.fst hd hp)
    (fun u => enlarged_full (full u)) ha sys (fun u => subdivide_feasible (feas u))
    (fun u => OptionTape.short_projects (enlarged_full (full u)) (ha u)
      (marks_price (x u) (D u) (p u) (s u) (t u)) (he u) (sys u) (subdivide_feasible (feas u)))
    (fun u => seed_nonempty (P u))

theorem Core.corrected_time (z : Core e x p s t) (hd : HasVertices e D) (hp : Ready e P)
    (H : ∀u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (Compact.prices (p u) {s u,t u}) (p u).π) :
    OptionTape.HasRecords e (fun u => corrected (P u) (H u)) :=
  OptionTape.adjusted_time z.subdivision (z.scaledRun_time hd hp H)

end ATSP.Runtime.ReturnTime
