/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGraph
public import ATSP.Runtime.GateTimeWinner

/-! # The cut masses and both orientation thresholds for path prices -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine Local Gate Deletion Scaled Scale
open Pricing (number)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D T : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}

theorem countRecords (h : HasRecords e G) : Runs e l :=
  (Scan.count h).congr fun _ => by simp [Process.records]

theorem readRecord (h : HasRecords e G) (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => (pack (vertex (n u)) (w u (I u)).prior,
      pack (vertex (n u)) (w u (I u)).zone,pack (vertex (n u)) ((G u).W (I u)),
      vector ((G u).lower (I u)),vertex (n u) (w u (I u)).i,vertex (n u) (w u (I u)).j,
      (w u (I u)).l.map (vertex (n u)))) := by
  apply (h.get hi (fun _ => by simp [Process.records])).congr
  intro u
  simp [Process.records,output,describe]

theorem aboveRecord (hg : HasRecords e G)
    (hi : Runs e (fun u => (I u).val)) (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => decide ((G u).Above (I u) (J u))) := by
  have a := readRecord hg hi
  have b := readRecord hg hj
  have aa : HasVertices e (fun u => (G u).W (I u)) := a.snd.snd.fst
  have ab : HasVertices e (fun u => (w u (J u)).zone) := b.snd.fst
  exact (hi.ltN hj).conj ((aa.eq (t := fun u => (G u).W (J u)) b.snd.snd.fst).conj
    (ab.subset (t := fun u => (w u (I u)).zone) a.snd.fst))

theorem amounts (hx : HasGraph e x) (hS : HasVertices e T) :
    Runs e (fun u => incoming (x u) (T u)) ∧ Runs e (fun u => outgoing (x u) (T u)) := by
  let l := fun u => Machine.ordered (vertex (n u)) (T u)
  let t := fun u => (Finset.univ \ T u)
  let a := fun u => vertex (n u)
  let z := setRead T e a
  let r := fun v : Cursor l => Machine.ordered (vertex (n v.w)) (t v.w)
  have he : HasVertices z (fun v => t v.w) := ((vertices hx.fst).diff hS).capture
  have hs : Runs z (fun v => vertex (n v.w) v.item) := HasSet.item
  have h : HasGraph z (fun v => x v.w) := hx.capture
  have h' : HasGraph (setRead (fun v : Cursor l => t v.w) z (fun v => vertex (n v.w)))
      (fun u => x u.w.w) := h.capture
  constructor
  · exact hS.sum _ (he.sum _ (flow_time (Ω := Cursor r) (i := fun v => v.item)
      (j := fun v => v.w.item) h' HasSet.item hs.capture))
  · exact hS.sum _ (he.sum _ (flow_time (Ω := Cursor r) (j := fun v => v.item)
      (i := fun v => v.w.item) h' hs.capture HasSet.item))

theorem flow_at_time (o : Bool) (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun u => (I u).val)) :
    HasGraph e (fun u => lowerAt (G u) (I u) o) := by
  have hb : HasGraph e (fun u => (G u).lower (I u)) :=
    hx.fst.pair (readRecord hg hi).snd.snd.snd.fst
  cases o
  · exact hb
  · exact transpose_time (difference_time hx hb)

theorem masses_time (o : Bool) (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => Local.input (G u) (I u) o) ∧ Runs e (fun u => Local.exit (G u) (I u) o) :=
  amounts (flow_at_time o hx hg hi) (T := fun u => (w u (I u)).zone) (readRecord hg hi).snd.fst

theorem single_side_time (o : Bool) (hx : HasGraph e x) (hg : HasRecords e G) :
    HasSet e (fun _ => number)
      (fun u => Finset.univ.image fun i => 1 / Local.exit (G u) i o) := by
  let L := fun u => (Finset.univ : Finset (Fin (l u)))
  let z := setRead L e (fun u => Pricing.vertex (l u))
  have hi : Runs z (fun u => u.item.val) := HasSet.item
  have he := (masses_time (e := z) (G := fun v => G v.w)
    (I := fun v => v.item) o hx.capture hg.capture hi).2
  exact (Pricing.vertices (countRecords hg)).image (fun u i => 1 / Local.exit (G u) i o)
    ((Runs.const 1).div he)

theorem thresholds_time (hx : HasGraph e x) (hg : HasRecords e G) :
    HasSet e (fun _ => number) (fun u => thresholds (G u)) := by
  apply ((single_side_time false hx hg).union (single_side_time true hx hg)).congr
  intro u
  apply congrArg (pack number)
  ext a
  simp only [thresholds,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨(i,false),hi⟩
    · exact ⟨(i,true),hi⟩
  · rintro ⟨⟨i,b⟩,hi⟩
    cases b
    · exact Or.inl ⟨i,hi⟩
    · exact Or.inr ⟨i,hi⟩

end ATSP.Runtime.OptionTape
