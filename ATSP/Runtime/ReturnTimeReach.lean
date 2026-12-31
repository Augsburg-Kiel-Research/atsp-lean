/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTags
public import ATSP.Runtime.ReturnChain
public import ATSP.Runtime.ReturnMetric
public import ATSP.Runtime.EulerDiameter

/-! # Computing the ordered components and their internal route tables -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices.Compact Finset

variable {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R} {n : Ω → ℕ}
    {s t v : ∀ u, Fin (n u)} {p : ∀ u, Point (Fin (n u))}
    {x : ∀ u, Amount (Fin (n u))}

theorem first_time {I : Ω → Type} [Inhabited A] {L : ∀ u, List (I u)}
    {a : ∀ u, I u → A} {f : ∀ u, I u → Bool} {i : ∀ u, I u}
    (hl : Scan e L a) (hf : Runs (read L e a) (fun u => f u.w u.item))
    (ok : ∀ u, (L u).find? (f u) = some (i u)) :
    Runs e (fun u => a u (i u)) := by
  apply ((Runs.atIndex (hl.filter f hf) (.const 0)).getD (.const default)).congr
  intro u
  rw [← List.head?_eq_getElem?,List.head?_map,List.head?_filter,ok]
  rfl

theorem region_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val)) :
    HasVertices e (fun u => Return.region (x u) (v u)) := by
  apply (Reach.scc_time hx (vertices hx.fst) hv).congr
  intro u
  have eq : Reach.adj (x u) univ = fun i j => 0 < x u (i,j) := by
    funext i j
    simp [Reach.adj]
  apply congrArg (pack (vertex (n u)))
  ext i
  simp only [Reach.scc,Return.region,Reach.component_iff,Reach.component_iff,eq]

theorem representative_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val)) :
    Runs e (fun u => (Return.representative (finOrder (n u)).full (x u) (v u)).val) := by
  let L := fun u => (finOrder (n u)).items
  let a := fun u (i : Fin (n u)) => i.val
  have hl : Scan e L a := GateTape.verts hx.fst
  have hd : HasVertices (read L e a) (fun q => Return.region (x q.w) (v q.w)) :=
    (region_time hx hv).capture
  refine first_time (a := a)
    (i := fun u => Return.representative (finOrder (n u)).full (x u) (v u))
    (f := fun u i => decide (i ∈ Return.region (x u) (v u))) hl
    (hd.mem (i := fun q => q.item) (Runs.item _ _ _)) ?_
  intro u
  exact (Option.some_get _).symm

theorem roots_time (hx : Reach.HasGraph e x) :
    HasVertices e (fun u => Return.roots (finOrder (n u)).full (x u)) := by
  refine (vertices hx.fst).image (fun u => Return.representative (finOrder (n u)).full (x u)) ?_
  exact representative_time
    (e := setRead (fun u => (univ : Finset (Fin (n u)))) e (fun u => vertex (n u)))
    (x := fun q => x q.w) (v := fun q => q.item) hx.capture HasSet.item

theorem restrict_time {I : Ω → Type} {L : ∀ u, List (I u)} {a : ∀ u, I u → A}
    {f : ∀ u, I u → Bool} {P : ∀ u, I u → Prop}
    (ok : ∀ u i, f u i ↔ P u i) (hl : Scan e L a)
    (hf : Runs (read L e a) (fun u => f u.w u.item)) :
    Scan e (fun u => Return.sublist (L u) (f u) (ok u)) (fun u j => a u j.val) := by
  apply (hl.filter f hf).congr
  intro u
  exact (List.attachWith_map_val (f := a u) (p := P u)
    (fun j hj => (ok u j).mp (List.mem_filter.mp hj).2)).symm

theorem members_time {D : ∀ u, Finset (Fin (n u))} (hn : Runs e n) (hd : HasVertices e D) :
    Scan e (fun u => Return.members (List.finRange (n u)) (D u)) (fun _ i => i.val.val) := by
  let L := fun u => (finOrder (n u)).items
  let a := fun u (i : Fin (n u)) => i.val
  have ht : HasVertices (read L e a) (fun q => D q.w) := hd.capture
  exact restrict_time (L := L) (a := a) (P := fun u i => i ∈ D u)
    (f := fun u i => decide (i ∈ D u)) (fun _ _ => decide_eq_true_iff) (GateTape.verts hn)
    (ht.mem (i := fun q => q.item) (Runs.item _ _ _))

theorem internal_time (hx : Reach.HasGraph e x) (hv : Runs e (fun u => (v u).val)) :
    Scan e (fun u => Return.internal (List.finRange (n u)) (x u) (v u))
      (fun _ i => i.val.val) := by
  let L := fun u => (finOrder (n u)).items
  let a := fun u (i : Fin (n u)) => i.val
  have ht : HasVertices (read L e a) (fun q => Return.region (x q.w) (v q.w)) :=
    (region_time hx hv).capture
  exact restrict_time (L := L) (a := a) (P := fun u i => i ∈ component (x u) (v u))
    (f := fun u i => decide (i ∈ Return.region (x u) (v u)))
    (fun _ _ => by rw [decide_eq_true_eq,Return.region_eq]) (GateTape.verts hx.fst)
    (ht.mem (i := fun q => q.item) (Runs.item _ _ _))

variable {i j : ∀ u, component (x u) (v u)}

theorem distance_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hv : Runs e (fun u => (v u).val)) (hi : Runs e (fun u => (i u).val.val))
    (hj : Runs e (fun u => (j u).val.val)) :
    Runs e (fun u => Return.distance (List.finRange (n u)) (x u) (s u) (t u)
      (p u) (v u) (i u) (j u)) :=
  EulerPaths.dist_time (L := fun u => List.finRange (n u)) (p := p) (B := fun u => {s u,t u})
    (s := fun u => (i u).val) (t := fun u => (j u).val)
    (GateTape.verts hx.fst) hx (region_time hx hv) (hp.list (terminals_time hs ht)) hi hj

theorem segment_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hv : Runs e (fun u => (v u).val)) (hi : Runs e (fun u => (i u).val.val))
    (hj : Runs e (fun u => (j u).val.val)) :
    Scan e (fun u => Return.segment (List.finRange (n u)) (x u) (s u) (t u)
      (p u) (v u) (i u,j u)) (fun u => vertex (n u)) :=
  EulerPaths.terminal_time (L := fun u => List.finRange (n u)) (a := s) (b := t)
    (s := fun u => (i u).val) (t := fun u => (j u).val)
    (GateTape.verts hx.fst) hx hp (terminals_time hs ht) (region_time hx hv) hi hj

end ATSP.Runtime.ReturnTime
