/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeReach

/-! # Computing the circular successor and predecessor of a support component -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Finset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t v w : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {D E : ∀ u, Finset (Fin (n u))}

theorem arc_time (hx : Reach.HasGraph e x) (hd : HasVertices e D)
    (hv : Runs e (fun u => (v u).val)) (hw : Runs e (fun u => (w u).val)) :
    Runs e (fun u => decide (w u ∉ D u ∧ 0 < x u (v u,w u))) :=
  (hd.mem (i := w) hw).compl.conj ((Runs.const 0).lt (Reach.flow_time hx hv hw))

attribute [local instance 5000] Finset.decidableExistsAndFinsetCoe

theorem leaving_time (hx : Reach.HasGraph e x) (hd : HasVertices e D) (he : HasVertices e E)
    (hv : Runs e (fun u => (v u).val)) :
    Runs e (fun u => decide (∃ j ∈ E u, j ∉ D u ∧ 0 < x u (v u,j))) := by
  refine he.existsMem (fun u j => j ∉ D u ∧ 0 < x u (v u,j)) ?_
  exact arc_time (e := setRead E e (fun u => vertex (n u))) (x := fun u => x u.w)
    (D := fun u => D u.w) (v := fun u => v u.w) (w := fun u => u.item)
    hx.capture hd.capture hv.capture HasSet.item

theorem adjacent_time (hx : Reach.HasGraph e x) (hd : HasVertices e D) (he : HasVertices e E) :
    Runs e (fun u => decide (∃ i ∈ D u, ∃ j ∈ E u, j ∉ D u ∧ 0 < x u (i,j))) := by
  refine hd.existsMem (fun u i => ∃ j ∈ E u, j ∉ D u ∧ 0 < x u (i,j)) ?_
  exact leaving_time (e := setRead D e (fun u => vertex (n u))) (x := fun u => x u.w)
    (D := fun u => D u.w) (E := fun u => E u.w) (v := fun u => u.item)
    hx.capture hd.capture he.capture HasSet.item

theorem follows_time (hx : Reach.HasGraph e x) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) (hv : Runs e (fun u => (v u).val))
    (hw : Runs e (fun u => (w u).val)) :
    Runs e (fun u => Return.follows (x u) (s u) (t u) (v u) (w u)) := by
  have hd := region_time hx hv
  have he := region_time hx hw
  apply (((hd.mem (i := t) ht).conj (he.mem (i := s) hs)).disj
    (adjacent_time hx hd he)).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  simp only [Return.follows,decide_eq_true_eq]

variable {r : ∀ u, D u}

theorem next_time (hx : Reach.HasGraph e x) (hd : HasVertices e D)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hr : Runs e (fun u => (r u).val.val))
    (rep : ∀ u, Representatives (x u) (D u)) (feas : ∀ u, PathFeasible (s u) (t u) (x u)) :
    Runs e (fun u =>
      ((Return.chain (finOrder (n u)).full (rep u) (feas u)).next (r u)).val.val) := by
  let L := fun u => Return.members (List.finRange (n u)) (D u)
  let a := fun u (j : D u) => j.val.val
  refine first_time (L := L) (a := a)
    (i := fun u => (Return.chain (finOrder (n u)).full (rep u) (feas u)).next (r u))
    (f := fun u j => Return.follows (x u) (s u) (t u) (r u).val j.val)
    (members_time hx.fst hd) ?_ (fun _ => (Option.some_get _).symm)
  exact follows_time (e := read L e a) (x := fun u => x u.w)
    (s := fun u => s u.w) (t := fun u => t u.w)
    (v := fun u => (r u.w).val) (w := fun u => u.item.val)
    hx.capture hs.capture ht.capture hr.capture (Runs.item _ _ _)

theorem prev_time (hx : Reach.HasGraph e x) (hd : HasVertices e D)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hr : Runs e (fun u => (r u).val.val))
    (rep : ∀ u, Representatives (x u) (D u)) (feas : ∀ u, PathFeasible (s u) (t u) (x u)) :
    Runs e (fun u =>
      ((Return.chain (finOrder (n u)).full (rep u) (feas u)).next.symm (r u)).val.val) := by
  let L := fun u => Return.members (List.finRange (n u)) (D u)
  let a := fun u (j : D u) => j.val.val
  refine first_time (L := L) (a := a)
    (i := fun u => (Return.chain (finOrder (n u)).full (rep u) (feas u)).next.symm (r u))
    (f := fun u j => Return.follows (x u) (s u) (t u) j.val (r u).val)
    (members_time hx.fst hd) ?_ (fun _ => (Option.some_get _).symm)
  exact follows_time (e := read L e a) (x := fun u => x u.w)
    (s := fun u => s u.w) (t := fun u => t u.w)
    (v := fun u => u.item.val) (w := fun u => (r u.w).val)
    hx.capture hs.capture ht.capture (Runs.item _ _ _) hr.capture

end ATSP.Runtime.ReturnTime
