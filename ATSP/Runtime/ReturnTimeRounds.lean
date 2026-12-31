/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeDirections

/-! # Both passes, including the final endpoint and mass vectors -/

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

abbrev backStops := fun u => Return.pass (Return.first (x u)) (succOf rep feas u)
  (backStep rep feas hn u) (Fintype.card (Fin (n u)) + 1)

abbrev frontStops := fun u => Return.pass (Return.first (x u)) (predOf rep feas u)
  (frontStep rep feas hn u) (Fintype.card (Fin (n u)) + 1)

abbrev backResult := fun u => Return.backward (orderOf rep feas u) (metricOf x hn u)
  (inPeak feas hn u) (finOrder (n u)).full (p u) 2.807

abbrev frontResult := fun u => Return.forward (orderOf rep feas u) (metricOf x hn u)
  (outPeak feas hn u) (finOrder (n u)).full (p u) 2.807

namespace Core
variable (z : Core e x p s t) (hd : HasVertices e D) {j : ∀ u, D u}

include z hd

theorem backRounds : Query e (indexOf D) (fun u i => (backStops rep feas hn u i).val.val) :=
  pass_time (f := succOf rep feas) (k := backStep rep feas hn)
    z.graph.fst hd (z.successor rep feas hd) (z.backUpdate rep feas hn hd)

theorem frontRounds : Query e (indexOf D) (fun u i => (frontStops rep feas hn u i).val.val) :=
  pass_time (f := predOf rep feas) (k := frontStep rep feas hn)
    z.graph.fst hd (z.predecessor rep feas hd) (z.frontUpdate rep feas hn hd)

theorem backFinal (hj : Runs e (fun u => (j u).val.val)) :
    Runs e (fun u => (port ((backResult rep feas hn u).trials (j u)).label.val,
      ((backResult rep feas hn u).trials (j u)).stop.val.val)) ∧
    Query e (exitOf feas (fun u => (j u).val)) (fun u => (backResult rep feas hn u).y (j u)) := by
  let k := fun u => succOf rep feas u (j u)
  have hk := (z.backRounds rep feas hn hd).get (i := k)
    (next_time z.graph hd z.start z.stop hj rep feas)
  have l := z.backContext rep feas hn hd (j := j) (k := fun u => backStops rep feas hn u (k u))
    hj hk
  exact z.backDecision hn hj l

theorem frontFinal (hj : Runs e (fun u => (j u).val.val)) :
    Runs e (fun u => (port ((frontResult rep feas hn u).trials (j u)).label.val,
      ((frontResult rep feas hn u).trials (j u)).stop.val.val)) ∧
    Query e (entryOf feas (fun u => (j u).val)) (fun u => (frontResult rep feas hn u).portions (j u)) := by
  let k := fun u => predOf rep feas u (j u)
  have hk := (z.frontRounds rep feas hn hd).get (i := k)
    (prev_time z.graph hd z.start z.stop hj rep feas)
  have l := z.frontContext rep feas hn hd (j := j) (k := fun u => frontStops rep feas hn u (k u))
    hj hk
  exact z.frontDecision hn hj l

theorem frontMass (hj : Runs e (fun u => (j u).val.val)) :
    Query e (exitOf feas (fun u => (j u).val)) (fun u => (frontResult rep feas hn u).y (j u)) := by
  let k := fun u => succOf rep feas u (j u)
  have hh := (z.frontFinal rep feas hn hd (j := k)
    (next_time z.graph hd z.start z.stop hj rep feas)).2
  constructor
  intro Γ S _ g r i hg hi
  have zz := z.base r hg
  have h := pair_time (r := fun y => j (r y)) (a := i) (feas := fun y => feas (r y))
    zz.graph (hd.base (p := r) hg) zz.start zz.stop (hj.base (p := r) hg) hi
    (fun y => rep (r y))
  exact hh.run r (fun y => (orderOf rep feas (r y)).pair (j (r y)) (i y)) hg h

end Core
end ATSP.Runtime.ReturnTime
