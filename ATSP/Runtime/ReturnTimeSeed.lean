/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimePlans
public import ATSP.Runtime.OptionTape
public import ATSP.Runtime.ReturnIndex
public import ATSP.Runtime.ReturnMarkers

/-! # Subdividing the return edge and forming the compulsory seed -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact Finset
open OptionTape (V)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {feas : ∀ u, PathFeasible (s u) (t u) (x u)} {P : ∀ u, ReturnPlan (feas u) (D u)}

abbrev numberOf (n : Ω → ℕ) := fun u (i : V (n u)) => OptionTape.vertex (n u) i

theorem extended_time (hn : Runs e n) :
    OptionTape.HasOrder e (fun u => Return.enlarged (List.finRange (n u))) := by
  have h := EulerPaths.fin_order hn
  have k := h.mapTo (J := fun u => V (n u)) (fun _ => some) (numberOf n)
    ((Runs.item _ _ _).plus (.const 1))
  exact k.cons (i := fun _ => none) (.const 0)

theorem embed_time (hd : HasVertices e D) :
    OptionTape.HasVertices e (fun u => embed (D u)) :=
  hd.image (fun _ => some) (HasSet.item.plus (.const 1))

theorem seed_time (hn : Runs e n) (hd : HasVertices e D) (hp : Ready e P) :
    OptionTape.HasVertices e (fun u => seed (P u)) := by
  let a : ∀ u, D u ↪ ℕ := fun u => ⟨indexOf D u,fun _ _ h => Subtype.ext (Fin.ext h)⟩
  let L := fun u => (univ : Finset (D u))
  have h : HasSet e a L := by
    apply (Scan.toSet (a := a) (members_time hn hd)).congr
    intro u
    exact congrArg (pack (a u)) (Return.set_eq (Return.members_full (finOrder _).full _))
  refine HasSet.insert (i := fun _ => none) (h.biUnion (fun u i => embed ((P u).middle i).visits)
    ?_) (.const 0)
  have hm := hp.middle.run (g := setRead L e a) Cursor.w (fun u => u.item)
    (Runs.input _).fst HasSet.item
  exact embed_time (e := setRead L e a) (n := fun u => n u.w) (D := fun u => ((P u.w).middle u.item).visits)
    (Scan.toSet (e := setRead L e a) (a := fun u => vertex (n u.w)) (l := fun u => visits ((P u.w).middle u.item))
      (hm.fst.cons hm.snd.snd))

theorem subdivide_time (hx : Reach.HasGraph e x) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) :
    OptionTape.HasGraph e (fun u => subdivide (s u) (t u) (x u)) := by
  let L := fun u => OptionTape.order (n u)
  let a := fun u => Prod.map (numberOf n u) (numberOf n u)
  let M := fun u => L u ×ˢ L u
  have hl : Scan e L (numberOf n) := extended_time hx.fst
  have hi := Runs.item M e a
  have hq : Runs (read M e a) (fun u => subdivide (s u.w) (t u.w) (x u.w) u.item) := by
    have inArc := ind_time hi.snd (hs.capture.plus (.const 1))
    have outArc := ind_time hi.fst (ht.capture.plus (.const 1))
    have internal := val_time hx.fst.capture hx.snd.capture
      (hi.fst.subN (.const 1)) (hi.snd.subN (.const 1))
    apply ((hi.fst.equal (.const 0)).branch inArc
      ((hi.snd.equal (.const 0)).branch outArc internal)).congr
    intro u
    rcases u.item with ⟨_|i,_|j⟩ <;>
      simp [a,numberOf,ind,subdivide,Fin.val_inj,val_vector]
  refine hx.fst.pair ?_
  apply ((product_time hl hl).map (fun u => subdivide (s u) (t u) (x u)) hq).congr
  intro u
  change ((L u).flatMap fun i => (L u).map (Prod.mk i)).map (subdivide (s u) (t u) (x u)) = _
  rw [List.map_flatMap]
  simp only [List.map_map,Function.comp_def,OptionTape.vector,L]

end ATSP.Runtime.ReturnTime
