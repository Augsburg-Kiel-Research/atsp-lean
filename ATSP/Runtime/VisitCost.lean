/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.VisitHistory
public import ATSP.Runtime.OwnerTime
public import ATSP.Runtime.SplitTime

/-! # Updating the two cut tests after a deletion -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open ATSP.Machine Pricing Reach Rank Finset

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x q : ∀ t, Amount (Fin (n t))} {S T : ∀ t, Finset (Fin (n t))}
    {i j : ∀ t, Fin (n t)}

def side {V : Type} (b : Bool) (x q : Amount V) : Amount V :=
  if b then rev (x-q) else q

theorem side_time (b : Bool) (hx : HasGraph e x) (hq : HasGraph e q)
    (hi : Runs e (fun t => (i t).val)) (hj : Runs e (fun t => (j t).val)) :
    Runs e (fun t => side b (x t) (q t) (i t,j t)) := by
  cases b
  · exact flow_time hq hi hj
  · exact (flow_time hx hj hi).sub (flow_time hq hj hi)

theorem one_time (b : Bool) (hx : HasGraph e x) (hq : HasGraph e q)
    (hs : HasVertices e S) (hi : Runs e (fun t => (i t).val)) :
    Runs e (fun t => ∑ j ∈ S t, side b (x t) (q t) (i t,j)) := by
  refine hs.sum (fun t j => side b (x t) (q t) (i t,j)) ?_
  exact side_time (e := setRead S e (fun t => vertex (n t)))
    (x := fun u => x u.w) (q := fun u => q u.w)
    (i := fun u => i u.w) (j := fun u => u.item) b hx.capture hq.capture hi.capture HasSet.item

theorem cut_time (b : Bool) (hx : HasGraph e x) (hq : HasGraph e q)
    (ht : HasVertices e T) : Runs e (fun t => outgoing (side b (x t) (q t)) (T t)) := by
  refine ht.sum (fun t i => ∑ j ∈ univ \ T t, side b (x t) (q t) (i,j)) ?_
  exact one_time (e := setRead T e (fun t => vertex (n t)))
    (x := fun u => x u.w) (q := fun u => q u.w) (S := fun u => univ \ T u.w)
    (i := fun u => u.item) b hx.capture hq.capture ((vertices hx.fst).diff ht).capture HasSet.item

theorem high_time (hx : HasGraph e x) (hq : HasGraph e q) (ht : HasVertices e T) :
    Runs e (fun t => high (x t) (q t) (T t)) :=
  ((Runs.const (1/2)).le (cut_time false hx hq ht)).conj
    ((Runs.const (1/2)).le (cut_time true hx hq ht))

end ATSP.Runtime.Process.Journal
