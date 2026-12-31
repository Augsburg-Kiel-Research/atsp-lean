/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTrials

/-! # The two expected-distance maxima on each strong component -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t v : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))}

structure Core (e : Ω → R) {n : Ω → ℕ} (x : ∀ u, Amount (Fin (n u)))
    (p : ∀ u, Point (Fin (n u))) (s t : ∀ u, Fin (n u)) : Prop where
  graph : Reach.HasGraph e x
  heights : HasHeights e p
  start : Runs e (fun u => (s u).val)
  stop : Runs e (fun u => (t u).val)

abbrev metricOf (x : ∀ u, Amount (Fin (n u))) (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A) :=
  fun u => Return.metrics (finOrder (n u)).full (x u) (hn u)

abbrev vertexOf (x : ∀ u, Amount (Fin (n u))) (v : ∀ u, Fin (n u)) :=
  fun u (i : component (x u) (v u)) => i.val.val

abbrev exitOf (feas : ∀ u, PathFeasible (s u) (t u) (x u)) (v : ∀ u, Fin (n u)) :=
  fun u (i : Exits (feas u) (v u)) => port i.val

abbrev entryOf (feas : ∀ u, PathFeasible (s u) (t u) (x u)) (v : ∀ u, Fin (n u)) :=
  fun u (i : Entrances (feas u) (v u)) => port i.val

namespace Core
variable (z : Core e x p s t)

include z

theorem base {Γ S : Type} [Code S] {g : Γ → S} (r : Γ → Ω) (he : Runs g (fun y => e (r y))) :
    Core g (fun y => x (r y)) (fun y => p (r y)) (fun y => s (r y)) (fun y => t (r y)) :=
  ⟨z.graph.base (p := r) he,z.heights.base (p := r) he,z.start.base (p := r) he,
    z.stop.base (p := r) he⟩

theorem book : Runs e (fun u => ledger (p u) {s u,t u}) :=
  z.heights.list (terminals_time z.start z.stop)

variable (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A)

theorem exitMass (hv : Runs e (fun u => (v u).val)) :
    Query e (exitOf feas v) (fun u => Return.exitWeight (feas u) (v u)) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  exact outward_time (v := fun y => v (r y)) (a := fun y => (i y).val)
    zz.graph (hv.base (p := r) hg) zz.stop hi

theorem entryMass (hv : Runs e (fun u => (v u).val)) :
    Query e (entryOf feas v) (fun u => Return.entryWeight (feas u) (v u)) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  exact inward_time (v := fun y => v (r y)) (a := fun y => (i y).val)
    zz.graph (hv.base (p := r) hg) zz.start hi

theorem cost (hv : Runs e (fun u => (v u).val)) :
    Query e (fun u => Prod.map (vertexOf x v u) (vertexOf x v u))
      (fun u i => (metricOf x hn u (v u)).cost i.1 i.2) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  exact distance_time (v := fun y => v (r y)) (i := fun y => (i y).1) (j := fun y => (i y).2)
    zz.graph zz.heights zz.start zz.stop (hv.base (p := r) hg) hi.fst hi.snd

theorem exitMean (hv : Runs e (fun u => (v u).val)) :
    Query e (vertexOf x v) (fun u => Return.exitMean (List.finRange (n u)) (feas u)
      (metricOf x hn u) (v u)) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have hl := exits_time (fun y => feas (r y)) zz.graph (hv.base (p := r) hg) zz.stop
  refine sum_time (a := fun y => exitOf feas v (r y))
    (q := fun y j => Return.exitWeight (feas (r y)) (v (r y)) j *
      (metricOf x hn (r y) (v (r y))).cost j.val.1 (i y)) hl
    (fun _ => (port_inj _).comp Subtype.val_injective) ?_
  constructor
  intro Δ T _ h f j hh hj
  have he := hg.base (p := f) hh
  exact ((z.exitMass feas hv).run (r ∘ f) j he hj).mul
    ((z.cost hn hv).run (r ∘ f) (fun y => ((j y).val.1,i (f y))) he
      (hj.fst.pair (hi.base (p := f) hh)))

theorem entryMean (hv : Runs e (fun u => (v u).val)) :
    Query e (vertexOf x v) (fun u => Return.entryMean (List.finRange (n u)) (feas u)
      (metricOf x hn u) (v u)) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have hl := entrances_time (fun y => feas (r y)) zz.graph (hv.base (p := r) hg) zz.start
  refine sum_time (a := fun y => entryOf feas v (r y))
    (q := fun y j => Return.entryWeight (feas (r y)) (v (r y)) j *
      (metricOf x hn (r y) (v (r y))).cost (i y) j.val.1) hl
    (fun _ => (port_inj _).comp Subtype.val_injective) ?_
  constructor
  intro Δ T _ h f j hh hj
  have he := hg.base (p := f) hh
  exact ((z.entryMass feas hv).run (r ∘ f) j he hj).mul
    ((z.cost hn hv).run (r ∘ f) (fun y => (i (f y),(j y).val.1)) he
      ((hi.base (p := f) hh).pair hj.fst))

theorem highest {q : ∀ u, component (x u) (v u) → ℚ}
    (hv : Runs e (fun u => (v u).val)) (hq : Query e (vertexOf x v) q) :
    Runs e (fun u => Return.highest (finOrder (n u)).full (x u) (v u) (q u)) := by
  have f := fun u => Return.internal_full (finOrder (n u)).full (x u) (v u)
  have ne : ∀ u, Nonempty (component (x u) (v u)) := fun u => ⟨v u,self_component _ _⟩
  exact hq.get (i := fun u => Return.maximize (f u) (ne u) (q u))
    (maximize_time (internal_time z.graph hv) hq f ne)

theorem exitPeak (hv : Runs e (fun u => (v u).val)) :
    Runs e (fun u => Return.exitPeak (finOrder (n u)).full (feas u) (metricOf x hn u) (v u)) :=
  z.highest hv (z.exitMean feas hn hv)

theorem entryPeak (hv : Runs e (fun u => (v u).val)) :
    Runs e (fun u => Return.entryPeak (finOrder (n u)).full (feas u) (metricOf x hn u) (v u)) :=
  z.highest hv (z.entryMean feas hn hv)

end Core
end ATSP.Runtime.ReturnTime
