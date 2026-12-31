/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeSeed

/-! # A sparse ledger for the subdivided support including one unit marker per root -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Finset
open OptionTape (V)
open Prices.Compact (Point)

variable {m : ℕ}

def embedCode (S : Finset (Fin m)) := pack (OptionTape.vertex m) (embed S)

def marks (x : Amount (Fin m)) (D : Finset (Fin m)) (p : Point (Fin m)) (s t : Fin m) :
    Ledger :=
  ((Machine.ordered (pack (vertex m)) (Sparse.valid p {s,t})).map fun S =>
    (embedCode S,rate p S)) ++
  (Machine.ordered (vertex m) D).map fun i => (embedCode (Return.region x i),1)

def dot (book : Ledger) (f : List ℕ → ℚ) := (book.map fun r => r.2 * f r.1).sum

theorem marks_dot (x : Amount (Fin m)) (D : Finset (Fin m)) (p : Point (Fin m))
    (s t : Fin m) (f : List ℕ → ℚ) :
    dot (marks x D p s t) f =
      Return.markedSum x D p s t (fun S => f (pack (OptionTape.vertex m) S)) := by
  rw [dot,marks,List.map_append,List.sum_append,List.map_map,List.map_map,
    ← List.sum_toFinset _ (ordered_nodup _ _),ordered_set,
    ← List.sum_toFinset _ (ordered_nodup _ _),ordered_set,
    Return.markedSum,Sparse.shores,Finset.sum_image]
  · simp only [Function.comp_def,one_mul,embedCode]
    exact congrArg (· + _) (Finset.sum_attach (Sparse.valid p {s,t})
      (fun S => rate p S * f (pack (OptionTape.vertex m) (embed S)))).symm
  · intro a _ b _ he
    exact Subtype.ext (congrArg (fun S : Shore {s,t} => S.val) he)

theorem marks_toll (x : Amount (Fin m)) (D : Finset (Fin m)) (p : Point (Fin m))
    (s t : Fin m) (i j : V m) :
    tollAt (marks x D p s t) (OptionTape.vertex m i) (OptionTape.vertex m j) =
      Return.markedEdge x D p s t i j := by
  let f := fun S => (entersList S (OptionTape.vertex m i) (OptionTape.vertex m j) +
    entersList S (OptionTape.vertex m j) (OptionTape.vertex m i)) / 2
  have he (S : Finset (V m)) (a b : V m) :
      entersList (pack (OptionTape.vertex m) S) (OptionTape.vertex m a)
        (OptionTape.vertex m b) = enters S (a,b) := by simp [entersList,enters]
  have h := marks_dot x D p s t f
  simp only [dot,f,he,← mul_div_assoc] at h
  exact h

def raw (book : Ledger) (S : List ℕ) := dot book (fun T => if T = S then 1 else 0)

theorem marks_price (x : Amount (Fin m)) (D : Finset (Fin m)) (p : Point (Fin m))
    (s t : Fin m) (A : Region (Fin m)) :
    raw (marks x D p s t) (pack (OptionTape.vertex m) A.val) =
      Return.markedPrice x D p s t A := by
  simp [raw,marks_dot,Return.markedPrice]

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}

theorem Core.marks (z : Core e x p s t) (hd : HasVertices e D) :
    Runs e (fun u => ReturnTime.marks (x u) (D u) (p u) (s u) (t u)) := by
  let l := fun u => Sparse.valid (p u) {s u,t u}
  let a := fun u => pack (vertex (n u))
  have hl := z.heights.valid (terminals_time z.start z.stop)
  have hc : HasHeights (setRead l e a) (fun u => p u.w) := z.heights.capture
  have h : HasVertices (setRead l e a) (fun u => u.item) := HasSet.item
  have hi := region_time (e := setRead D e (fun u => vertex (n u)))
    (x := fun u => x u.w) (v := fun u => u.item) z.graph.capture HasSet.item
  exact Runs.append (hl.scan.map (fun u S => (embedCode S,rate (p u) S))
    ((embed_time h).pair (hc.value h)))
    (hd.scan.map (fun u i => (embedCode (Return.region (x u) i),(1 : ℚ)))
      ((embed_time hi).pair (.const 1)))

theorem raw_time {l : Ω → Ledger} {S : Ω → List ℕ} (hl : Runs e l) (hs : Runs e S) :
    Runs e (fun u => raw (l u) (S u)) := by
  have h := Runs.slot (u := l) (e := e)
  exact (hl.select (fun u i => i.2 * if i.1 = S u then 1 else 0)
    (h.snd.mul ((h.fst.equal hs.capture).branch (.const 1) (.const 0)))).sum

end ATSP.Runtime.ReturnTime
