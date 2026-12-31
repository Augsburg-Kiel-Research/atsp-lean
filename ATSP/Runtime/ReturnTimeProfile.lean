/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRounds
public import ATSP.Runtime.ReturnPlans

/-! # Encoded return plans from the longest, forward and backward choices -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

abbrev Segment := ℕ × ℕ × List ℕ

def describe {m : ℕ} {x : Amount (Fin m)} {v : Fin m} (a : Middle x v) : Segment :=
  (a.start.val.val,a.stop.val.val,a.path.map Fin.val)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}

abbrev crossingOf (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (D : ∀ u, Finset (Fin (n u))) :=
  fun u (i : Rooted.Crossing (feas u) (D u)) => (i.1.val.val,port i.2.val)

structure Ready (e : Ω → R) {n : Ω → ℕ} {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {D : ∀ u, Finset (Fin (n u))} {feas : ∀ u, PathFeasible (s u) (t u) (x u)}
    (P : ∀ u, ReturnPlan (feas u) (D u)) : Prop where
  middle : Query e (indexOf D) (fun u j => describe ((P u).middle j))
  portion : Query e (crossingOf feas D) (fun u i => (P u).y i.1 i.2)

theorem Ready.base (h : Ready e P) {Γ S : Type} [Code S] {g : Γ → S}
    (r : Γ → Ω) (he : Runs g (fun y => e (r y))) : Ready g (fun y => P (r y)) :=
  ⟨h.middle.base r he,h.portion.base r he⟩

theorem Core.equalMass (z : Core e x p s t)
    {m : ∀ u (v : Fin (n u)), Middle (x u) v}
    (h : Query e (indexOf D) (fun u i => describe (m u i.val))) :
    Ready e (fun u => Return.ordinary (feas u) (D u) (m u)) := by
  refine ⟨h,⟨?_⟩⟩
  intro Γ S _ g r i hg hi
  exact ((z.base r hg).exitMass (fun y => feas (r y)) (v := fun y => (i y).1.val) hi.fst).get
    (i := fun y => (i y).2) hi.snd

variable {c : ∀ u, DirectedMetric (Fin (n u))}
    (rep : ∀ u, Representatives (x u) (D u)) (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (H : ∀ u, System (terminals (s u) (t u)) (arcCost (c u)) (x u)
      (prices (p u) {s u,t u}) (p u).π)

abbrev backPlan := fun u =>
  let b := backResult rep feas (fun u => (H u).nonneg) u
  (⟨b.selected (routing H u),b.y,b.feasible⟩ : ReturnPlan (feas u) (D u))

abbrev frontPlan := fun u =>
  let b := frontResult rep feas (fun u => (H u).nonneg) u
  (⟨b.selected (routing H u),b.y,b.feasible⟩ : ReturnPlan (feas u) (D u))

namespace Core
variable (z : Core e x p s t) (hd : HasVertices e D)
include z

theorem route {v : ∀ u, Fin (n u)} {i j : ∀ u, component (x u) (v u)}
    (hv : Runs e (fun u => (v u).val))
    (hi : Runs e (fun u => (i u).val.val)) (hj : Runs e (fun u => (j u).val.val)) :
    Runs e (fun u => describe ((routing H u).route (v u) (i u,j u))) :=
  hi.pair (hj.pair (segment_time z.graph z.heights z.start z.stop hv hi hj))

theorem longest (D : ∀ u, Finset (Fin (n u))) :
    Ready e (fun u => Return.longest (routing H u) (finOrder (n u)).full (feas u) (D u)) := by
  refine z.equalMass (m := fun u v => (routing H u).route v
    (Return.extreme (routing H u) (finOrder (n u)).full v)) ?_
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  let k := fun y => Return.extreme (routing H (r y)) (finOrder (n (r y))).full (i y).val
  have h := extreme_time (fun y => H (r y)) (v := fun y => (i y).val)
    zz.graph zz.heights zz.start zz.stop hi
  exact zz.route (fun y => H (r y)) (v := fun y => (i y).val)
    (i := fun y => (k y).1) (j := fun y => (k y).2) hi h.fst h.snd

include hd

theorem backward : Ready e (backPlan rep feas H) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩
  · intro Γ S _ g r i hg hi
    have zz := z.base r hg
    have h := (zz.backFinal (fun y => rep (r y)) (fun y => feas (r y))
      (fun y => (H (r y)).nonneg) (hd.base (p := r) hg) (j := i) hi).1
    let b := fun y => (backResult rep feas (fun u => (H u).nonneg) (r y)).trials (i y)
    exact zz.route (fun y => H (r y)) (v := fun y => (i y).val)
      (i := fun y => (b y).label.val.1) (j := fun y => (b y).stop) hi h.fst.fst h.snd
  · intro Γ S _ g r i hg hi
    have h := ((z.base r hg).backFinal (fun y => rep (r y)) (fun y => feas (r y))
      (fun y => (H (r y)).nonneg) (hd.base (p := r) hg) (j := fun y => (i y).1) hi.fst).2
    exact h.get (i := fun y => (i y).2) hi.snd

theorem forward : Ready e (frontPlan rep feas H) := by
  refine ⟨⟨?_⟩,⟨?_⟩⟩
  · intro Γ S _ g r i hg hi
    have zz := z.base r hg
    have h := (zz.frontFinal (fun y => rep (r y)) (fun y => feas (r y))
      (fun y => (H (r y)).nonneg) (hd.base (p := r) hg) (j := i) hi).1
    let b := fun y => (frontResult rep feas (fun u => (H u).nonneg) (r y)).trials (i y)
    exact zz.route (fun y => H (r y)) (v := fun y => (i y).val)
      (i := fun y => (b y).stop) (j := fun y => (b y).label.val.1) hi h.snd h.fst.fst
  · intro Γ S _ g r i hg hi
    have h := (z.base r hg).frontMass (fun y => rep (r y)) (fun y => feas (r y))
      (fun y => (H (r y)).nonneg) (hd.base (p := r) hg) (j := fun y => (i y).1) hi.fst
    exact h.get (i := fun y => (i y).2) hi.snd

end Core
end ATSP.Runtime.ReturnTime
