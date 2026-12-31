/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTrace

/-! # Lifting the two assignment walks to their saturated regions -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices.Compact Finset

def inside (L : Tags) (P : List Key) (i : ℕ) :=
  L.any (fun j => decide (j.2 ∈ P ∧ i ∈ j.2.1))

theorem inside_iff {m : ℕ} (s t : Fin m) (p : Point (Fin m))
    (l : List (Block (Fin m))) (i : Fin m) :
    inside (tags s t p) (l.map key) i.val = true ↔
      ∃ j b, PathPack.tag s t p j b ∈ l ∧ i ∈ (PathPack.tag s t p j b).1 := by
  simp only [inside,List.any_eq_true,tags_iff,decide_eq_true_eq]
  have ok (j) (b) : key (PathPack.tag s t p j b) ∈ l.map key ↔ PathPack.tag s t p j b ∈ l :=
    List.mem_map_of_injective key_inj
  constructor
  · rintro ⟨_,⟨j,b,rfl⟩,h,k⟩
    exact ⟨j,b,(ok _ _).mp h,(packed_mem (vertex m) _ _).mp k⟩
  · rintro ⟨j,b,h,k⟩
    exact ⟨_,⟨j,b,rfl⟩,(ok _ _).mpr h,(packed_mem (vertex m) _ _).mpr k⟩

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {p : ∀ u, Point (Fin (n u))}
    {x : ∀ u, Amount (Fin (n u))}

theorem inside_time {L : Ω → Tags} {P : Ω → List Key} {i : Ω → ℕ}
    (hL : Runs e L) (hP : Runs e P) (hi : Runs e i) :
    Runs e (fun x => inside (L x) (P x) (i x)) := by
  refine hL.records.any (fun x j => decide (j.2 ∈ P x ∧ i x ∈ j.2.1)) ?_
  have item := Runs.slot (u := L) (e := e)
  apply ((hP.capture.member item.snd).and (item.snd.fst.member hi.capture)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem zone_time (hn : Runs e n) (hL : Runs e (fun u => tags (s u) (t u) (p u)))
    {l : ∀ u, List (Block (Fin (n u)))} (hP : Scan e l (fun _ => key)) :
    HasVertices e (fun u => PathPack.zone (PathPack.tag (s u) (t u) (p u)) (l u)) := by
  apply ((vertices hn).filter
    (fun u i => ∃ j b, PathPack.tag (s u) (t u) (p u) j b ∈ l u ∧
      i ∈ (PathPack.tag (s u) (t u) (p u) j b).1) ?_).congr
  · intro u
    apply congrArg (pack (vertex (n u)))
    ext i
    simp only [PathPack.zone,mem_filter]
  let E := setRead (fun u => (univ : Finset (Fin (n u)))) e (fun u => vertex (n u))
  have hi : Runs E (fun q => q.item.val) := HasSet.item
  apply (inside_time (e := E) hL.capture (Runs.capture hP) hi).congr
  intro u
  exact Bool.eq_iff_iff.mpr ((inside_iff _ _ _ _ _).trans decide_eq_true_iff.symm)

theorem pack_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) (i : Fin 2) :
    Scan e (fun u => PathPack.pack (finOrder (n u)) (x u) (s u) (t u) (p u) i)
      (fun _ => key) := by
  have a := tag_time hp hs ht hs (.const true)
  have b := tag_time hp hs ht ht (.const true)
  apply (a.cons (Runs.append (trace_time hx hp hs ht i) b.single)).congr
  intro u
  simp only [PathPack.pack,Twins.expand,List.map_cons,List.map_append,
    List.map_map]
  rfl

theorem paths_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) (i : Fin 2) :
    Scan e (fun u => PathPack.paths (finOrder (n u)) (x u) (s u) (t u) (p u) i)
      (fun u => vertex (n u)) := by
  have hd := zone_time hx.fst (tags_time hp hs ht) (pack_time hx hp hs ht i)
  exact EulerPaths.terminal_time (L := fun u => (finOrder (n u)).items)
    (a := s) (b := t) (GateTape.verts hx.fst) hx hp (terminals_time hs ht) hd hs ht

end ATSP.Runtime.ReturnTime
