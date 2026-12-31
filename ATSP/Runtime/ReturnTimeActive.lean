/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeMarks
public import ATSP.Runtime.ReturnTimeNormalize
public import ATSP.Runtime.OptionReach

/-! # The complete list of active shores for both path schedules -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 170000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Finset
open OptionTape (V)
open Prices.Compact (Point)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}

theorem Core.candidates (z : Core e x p s t) (hd : HasVertices e D) :
    OptionTape.HasShores e (fun u =>
      Return.candidates (List.finRange (n u)) (x u) (D u) (p u) (s u) (t u)) := by
  let l := fun u => Paths.positiveList (List.finRange (n u)) (p u) {s u,t u}
  let a := fun u => pack (vertex (n u))
  have hl := EulerPaths.positive_time (EulerPaths.fin_order z.graph.fst)
    z.heights (terminals_time z.start z.stop)
  have h : HasVertices (read l e (fun u => a u)) (fun u => u.item) := Runs.item _ _ _
  let M := fun u => Return.members (List.finRange (n u)) (D u)
  have hr := region_time (e := read M e (indexOf D)) (x := fun u => x u.w)
    (v := fun u => u.item.val) z.graph.capture (Runs.item _ _ _)
  let b := fun u (S : Finset (V (n u))) => pack (OptionTape.vertex (n u)) S
  exact (hl.mapTo (fun _ => embed) b (embed_time h)).append
    ((members_time z.graph.fst hd).mapTo (fun u i => embed (Return.region (x u) i.val))
      b (embed_time hr))

theorem Core.positive (z : Core e x p s t) (hd : HasVertices e D)
    {A : ∀ u, Finset (V (n u))} (ha : OptionTape.HasVertices e A) :
    Runs e (fun u => decide (0 < if h : (A u).Nonempty ∧ Disjoint (A u) {none}
      then Return.markedPrice (x u) (D u) (p u) (s u) (t u) ⟨A u,h⟩ else 0)) := by
  have hn := (Runs.const 0).ltN ha.card
  have hm := (ha.mem (i := fun _ => none) (.const 0)).compl
  have h := raw_time (z.marks hd) ha
  apply ((Runs.const 0).lt ((hn.conj hm).branch h (.const 0))).congr
  intro u
  simp only [card_pos,disjoint_singleton_right]
  split
  · next hp => rw [marks_price _ _ _ _ _ ⟨A u,hp.1,disjoint_singleton_right.mpr hp.2⟩]
  · rfl

theorem Core.shoreList (z : Core e x p s t) (hd : HasVertices e D) :
    OptionTape.HasShores e (fun u =>
      Return.markedList (List.finRange (n u)) (x u) (D u) (p u) (s u) (t u)) := by
  let l := fun u => Return.candidates (List.finRange (n u)) (x u) (D u) (p u) (s u) (t u)
  let a := fun u (S : Finset (V (n u))) => pack (OptionTape.vertex (n u)) S
  have zz := z.base (g := read l e a) Cursor.w (Runs.input _).fst
  have h₁ : HasVertices (read l e a) (fun u => D u.w) := hd.capture
  have h₂ : OptionTape.HasVertices (read l e a) (fun u => u.item) := Runs.item _ _ _
  have h := zz.positive h₁ h₂
  have hh : Scan e l a := z.candidates hd
  exact hh.filter (fun u S => decide (0 < if h : S.Nonempty ∧ Disjoint S {none}
    then Return.markedPrice (x u) (D u) (p u) (s u) (t u) ⟨S,h⟩ else 0))
    h

theorem Core.active (z : Core e x p s t) (hd : HasVertices e D) :
    OptionTape.HasFamily e (fun u =>
      (Return.markedList (List.finRange (n u)) (x u) (D u) (p u) (s u) (t u)).toFinset) :=
  Scan.toSet (a := fun u => pack (OptionTape.vertex (n u))) (z.shoreList hd)

end ATSP.Runtime.ReturnTime
