/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlanTime
public import ATSP.Runtime.AdjustJoint

/-! # The initial LPs, deletion and correction as one uniform computation -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 350000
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

structure Prepared (e : Ω → R) {n : Ω → ℕ} {S : ∀ u, Finset (Fin (n u))}
    {r : ∀ u, Fin (n u)} {c : ∀ u, DirectedMetric (Fin (n u))}
    (t : ∀ u, Retain.Plan (Pivot.generate (solver standard)) standard (r u) (List.finRange (n u))
      (fun i => List.mem_finRange i) (c u) (S u)) : Prop where
  hn : Runs e n
  metric : Runs e (fun u => MetricTape.entries (c u))
  root : Runs e (fun u => (r u).val)
  seed : HasVertices e S
  graph : HasGraph e (fun u => (t u).a.1)
  prices : HasHeights e (fun u => (t u).a.2)
  original : HasRecords e (fun u => (t u).F)
  corrected : HasRecords e (fun u => (t u).G)

theorem prepare (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) (hs : HasVertices e S) : Prepared e t := by
  obtain ⟨hx,hp⟩ := inputs_time (t := t) hn hc hr
  have hf := deletion_time (t := t) hr hs hx hp
  exact ⟨hn,hc,hr,hs,hx,hp,hf,Adjust.adjusted_time (G := fun u => (t u).F) hx hf⟩

section
variable {m : ℕ} (a : DirectedMetric (Fin m)) (v : Fin m)

def rooted := Retain.tourPlan standard v (fun i => List.mem_finRange i) a
    (Finset.singleton_nonempty v)

def seeded (i : Fin m) (l : List (Fin m)) :=
  let z := initialTour standard a v
  Retain.fromInitial (Pivot.adequate (correct standard)) standard v (fun j => List.mem_finRange j)
    a (show (i :: l).toFinset.Nonempty from ⟨i,List.mem_toFinset.mpr List.mem_cons_self⟩)
    z.val z.property

private theorem order_eq : BoxLP.Order.ofList (List.finRange m)
    (fun i => List.mem_finRange i) = finOrder m := by
  unfold BoxLP.Order.ofList finOrder
  congr 1
  exact List.dedup_eq_self.mpr (List.nodup_finRange _)

private def usingOrder (o : BoxLP.Order (Fin m)) :=
  letI : BoxLP.Order (Fin m) := o
  let t := Retain.tourPlan standard v (fun i => List.mem_finRange i) a
    (Finset.singleton_nonempty v)
  t.tour t.maker

theorem rooted_eq : numberedTour a v = (rooted a v).tour (rooted a v).maker :=
  congrArg (usingOrder a v) order_eq

theorem seeded_eq :
    let w := SeedSearch.enlarged a v
    let j := seeded a v w.1 w.2
    largeTour standard (fun i => List.mem_finRange i) a v = j.seededTour j.maker w.1 w.2 := rfl
end

theorem prepare_rooted (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) :
    Prepared e (fun u => rooted (c u) (r u)) :=
  prepare hn hc hr (anchor_time (r := r) hr)

theorem prepare_seeded (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) :
    let w := fun u => SeedSearch.enlarged (c u) (r u)
    Prepared e (fun u => seeded (c u) (r u) (w u).1 (w u).2) := by
  intro w
  have h := SeedSearch.enlarged_time (r := r) hn hc hr
  have hl : HasOrder e (fun u => (w u).1 :: (w u).2) := h.fst.cons h.snd
  exact prepare hn hc hr (hl.toSet (a := fun u => vertex (n u)))

end ATSP.Runtime.PlanTime
