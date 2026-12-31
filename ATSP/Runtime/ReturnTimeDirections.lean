/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeChoice

/-! # The two directional updates on the chain of strong components -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    (rep : ∀ u, Representatives (x u) (D u)) (feas : ∀ u, PathFeasible (s u) (t u) (x u))
    (hn : ∀ u A, 0 ≤ prices (p u) {s u,t u} A)

abbrev succOf := fun u (j : D u) => (orderOf rep feas u).next j
abbrev predOf := fun u (j : D u) => (orderOf rep feas u).next.symm j

abbrev backLinks := fun u => Return.outContext (orderOf rep feas u) (metricOf x hn u)
  (inPeak feas hn u)

abbrev frontLinks := fun u => Return.inContext (orderOf rep feas u) (metricOf x hn u)
  (outPeak feas hn u)

abbrev backStep := fun u (j : D u) (i : component (x u) (succOf rep feas u j).val) =>
  (Return.outTrial (finOrder (n u)).full (feas u) (p u) (metricOf x hn u)
    2.807 (inPeak feas hn u) j.val (backLinks rep feas hn u j i)).stop

abbrev frontStep := fun u (j : D u) (i : component (x u) (predOf rep feas u j).val) =>
  (Return.inTrial (finOrder (n u)).full (feas u) (p u) (metricOf x hn u)
    2.807 (outPeak feas hn u) j.val (frontLinks rep feas hn u j i)).stop

namespace Core
variable (z : Core e x p s t) (hd : HasVertices e D) {j : ∀ u, D u}

include z hd

theorem successor :
    Query e (indexOf D) (fun u i => (succOf rep feas u i).val.val) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  exact next_time (r := i) zz.graph (hd.base (p := r) hg) zz.start zz.stop hi
    (fun y => rep (r y)) (fun y => feas (r y))

theorem predecessor :
    Query e (indexOf D) (fun u i => (predOf rep feas u i).val.val) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  exact prev_time (r := i) zz.graph (hd.base (p := r) hg) zz.start zz.stop hi
    (fun y => rep (r y)) (fun y => feas (r y))

theorem backContext {k : ∀ u, component (x u) (succOf rep feas u (j u)).val}
    (hj : Runs e (fun u => (j u).val.val)) (hk : Runs e (fun u => (k u).val.val)) :
    Query e (exitOf feas (fun u => (j u).val)) (fun u => backLinks rep feas hn u (j u) (k u)) := by
  let w := fun u => (succOf rep feas u (j u)).val
  have hw : Runs e (fun u => (w u).val) := next_time z.graph hd z.start z.stop hj rep feas
  have ht := (region_time z.graph hj).mem (i := t) z.stop
  have cost := z.cost hn hw
  have peak := z.entryPeak feas hn hw
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have hh := pair_time (r := fun y => j (r y)) (a := i) (feas := fun y => feas (r y))
    zz.graph (hd.base (p := r) hg) zz.start zz.stop (hj.base (p := r) hg) hi
    (fun y => rep (r y))
  have dist := cost.run r (fun y =>
    (k (r y),((orderOf rep feas (r y)).pair (j (r y)) (i y)).val.1)) hg
    ((hk.base (p := r) hg).pair hh.fst)
  exact (ht.base (p := r) hg).branch (.const 0) (dist.sub (peak.base (p := r) hg))

theorem frontContext {k : ∀ u, component (x u) (predOf rep feas u (j u)).val}
    (hj : Runs e (fun u => (j u).val.val)) (hk : Runs e (fun u => (k u).val.val)) :
    Query e (entryOf feas (fun u => (j u).val)) (fun u => frontLinks rep feas hn u (j u) (k u)) := by
  let w := fun u => (predOf rep feas u (j u)).val
  have hw : Runs e (fun u => (w u).val) := prev_time z.graph hd z.start z.stop hj rep feas
  have ht := (region_time z.graph hw).mem (i := t) z.stop
  have cost := z.cost hn hw
  have peak := z.exitPeak feas hn hw
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have hh := previous_time (w := fun y => j (r y)) (b := i) (feas := fun y => feas (r y))
    zz.graph (hd.base (p := r) hg) zz.start zz.stop (hj.base (p := r) hg) hi
    (fun y => rep (r y))
  have dist := cost.run r (fun y =>
    ((Return.previous (orderOf rep feas (r y)) (j (r y)) (i y)).val.1,k (r y))) hg
    (hh.fst.pair (hk.base (p := r) hg))
  exact (ht.base (p := r) hg).branch (.const 0) (dist.sub (peak.base (p := r) hg))

theorem backUpdate :
    Query e (side x (succOf rep feas)) (advance (f := succOf rep feas) (backStep rep feas hn)) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have l := zz.backContext (fun y => rep (r y)) (fun y => feas (r y)) (fun y => hn (r y))
    (hd.base (p := r) hg) (j := fun y => (i y).1) (k := fun y => (i y).2) hi.fst hi.snd
  exact (zz.backDecision (fun y => hn (r y)) hi.fst l).1.snd

theorem frontUpdate :
    Query e (side x (predOf rep feas)) (advance (f := predOf rep feas) (frontStep rep feas hn)) := by
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have l := zz.frontContext (fun y => rep (r y)) (fun y => feas (r y)) (fun y => hn (r y))
    (hd.base (p := r) hg) (j := fun y => (i y).1) (k := fun y => (i y).2) hi.fst hi.snd
  exact (zz.frontDecision (fun y => hn (r y)) hi.fst l).1.snd

end Core
end ATSP.Runtime.ReturnTime
