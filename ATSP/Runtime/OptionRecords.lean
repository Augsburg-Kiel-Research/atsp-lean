/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionVisit
public import ATSP.Runtime.AdjustJoint

/-! # Indexing the trail of return-arc deletions -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
open Deletion

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}

theorem count_time (h : HasRecords e G) : Runs e l :=
  (Scan.count h).congr fun _ => by simp [Process.records]

theorem record_time (h : HasRecords e G) (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => (pack (vertex (n u)) (w u (I u)).prior,
      pack (vertex (n u)) (w u (I u)).zone,pack (vertex (n u)) ((G u).W (I u)),
      vector ((G u).lower (I u)),vertex (n u) (w u (I u)).i,vertex (n u) (w u (I u)).j,
      (w u (I u)).l.map (vertex (n u)))) := by
  apply (h.get hi (fun _ => by simp [Process.records])).congr
  intro u
  simp [Process.records,output,describe]

theorem above_time (hg : HasRecords e G)
    (hi : Runs e (fun u => (I u).val)) (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => decide ((G u).Above (I u) (J u))) := by
  have a := record_time hg hi
  have b := record_time hg hj
  have aa : HasVertices e (fun u => (G u).W (I u)) := a.snd.snd.fst
  have ab : HasVertices e (fun u => (w u (J u)).zone) := b.snd.fst
  exact (hi.ltN hj).conj ((aa.eq (t := fun u => (G u).W (J u)) b.snd.snd.fst).conj
    (ab.subset (t := fun u => (w u (I u)).zone) a.snd.fst))



def pairCode (m : ℕ) (p : V m × V m) := (vertex m p.1,vertex m p.2)

theorem all_pairs_time {L : ∀ u, List (V (n u))} (ho : HasOrder e L) :
    Scan e (fun u => (L u).product (L u)) (fun u => pairCode (n u)) := by
  refine ho.bind (fun u i => (L u).map fun j => (i,j)) (fun u => pairCode (n u)) ?_
  have hi := Runs.item L e (fun u => vertex (n u))
  have hl : Scan (read L e (fun u => vertex (n u))) (fun q => L q.w)
      (fun q => vertex (n q.w)) := ho.capture
  exact hl.mapTo (fun q j => (q.item,j)) (fun q => pairCode (n q.w))
    (hi.capture.pair (Runs.item _ _ _))

end ATSP.Runtime.OptionTape
