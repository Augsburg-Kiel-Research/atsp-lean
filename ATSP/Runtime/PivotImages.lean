/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSelector
public import ATSP.Runtime.Additional
public import ATSP.Runtime.Join

/-! # The remote images and the graph for additional pivot paths -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.Pivot
open ATSP.Machine Pricing Reach ATSP.Local EulerPaths Finset
attribute [local instance 5000] Finset.decidableDforallFinset

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {A : ∀ t, Finset (Finset (Fin (n t)))}
    {v i j : ∀ t, Fin (n t)} {S : ∀ t, Finset (Fin (n t))}
    {As : ∀ t, List (Finset (Fin (n t)))}

theorem excludes_time (hs : HasVertices e S) (hv : Runs e (fun t => (v t).val)) :
    Runs e (fun t => decide (v t ∉ S t)) := (hs.mem (i := v) hv).compl

theorem remotes_time (ha : HasShores e As) (hv : Runs e (fun t => (v t).val)) :
    HasShores e (fun t => Paths.remotes (As t) (v t)) := by
  refine ha.filter (fun t S => decide (v t ∉ S)) ?_
  exact excludes_time (e := ATSP.Machine.read As e (fun t => pack (vertex (n t))))
    (S := fun u => u.item) (v := fun u => v u.w) (Runs.item _ _ _) hv.capture

theorem remote_time (ha : HasFamily e A) (hv : Runs e (fun t => (v t).val)) :
    HasFamily e (fun t => remote (A t) (v t)) := by
  refine ha.filter (fun t S => v t ∉ S) ?_
  exact excludes_time (e := setRead A e (fun t => pack (vertex (n t))))
    (S := fun u => u.item) (v := fun u => v u.w) HasSet.item hv.capture

theorem outer_time (ha : HasFamily e A) (hs : HasVertices e S) :
    Runs e (fun t => decide (∀ R ∈ A t, Disjoint R (S t) ∨ R ⊆ S t)) := by
  refine ha.forallMem (fun t R => Disjoint R (S t) ∨ R ⊆ S t) ?_
  have hi : HasVertices (setRead A e (fun t => pack (vertex (n t)))) (fun u => u.item) :=
    HasSet.item
  have hh : HasVertices (setRead A e (fun t => pack (vertex (n t)))) (fun u => S u.w) :=
    hs.capture
  exact (disjoint_time hi hh).disj (hi.subset hh)

theorem images_time (ha : HasFamily e A) (hv : Runs e (fun t => (v t).val)) :
    HasFamily e (fun t => images (A t) (v t)) := by
  let l := fun t => remote (A t) (v t)
  have h := remote_time ha hv
  refine h.filter (fun t M => ∀ R ∈ l t, Disjoint R M ∨ R ⊆ M) ?_
  exact outer_time (e := setRead l e (fun t => pack (vertex (n t))))
    (A := fun u => l u.w) (S := fun u => u.item) h.capture HasSet.item

theorem enabled_time (ha : HasFamily e A) (hv : Runs e (fun t => (v t).val))
    (hi : Runs e (fun t => (i t).val)) (hj : Runs e (fun t => (j t).val)) :
    Runs e (fun t => decide (∀ R ∈ A t, v t ∈ R → i t ∈ R → j t ∈ R)) := by
  refine ha.forallMem (fun t R => v t ∈ R → i t ∈ R → j t ∈ R) ?_
  have h : HasVertices (setRead A e (fun t => pack (vertex (n t)))) (fun u => u.item) :=
    HasSet.item
  exact (h.mem (i := fun u => v u.w) hv.capture).imp
    ((h.mem (i := fun u => i u.w) hi.capture).imp (h.mem (i := fun u => j u.w) hj.capture))

theorem graph_time (hx : HasGraph e x) (ha : HasFamily e A)
    (hv : Runs e (fun t => (v t).val)) :
    HasGraph e (fun t => Additional.graph (x t) (A t) (v t)) := by
  let ys := fun u => (List.finRange (n u)).product (List.finRange (n u))
  let z := ATSP.Machine.read ys e (fun _ => EulerPaths.arc)
  have i := Runs.item ys e (fun _ => EulerPaths.arc)
  have h := Reach.flow_time (e := z) (a := fun q => x q.w)
    (u := fun q => q.item.1) (v := fun q => q.item.2) hx.capture i.fst i.snd
  have b := enabled_time (e := z) (A := fun q => A q.w)
    (v := fun q => v q.w) (i := fun q => q.item.1) (j := fun q => q.item.2)
    ha.capture hv.capture i.fst i.snd
  exact hx.fst.pair ((all_pairs_time (fin_order hx.fst)).map
    (fun u => Additional.graph (x u) (A u) (v u)) (b.branch h (.const 0)))

end ATSP.Runtime.Pivot
