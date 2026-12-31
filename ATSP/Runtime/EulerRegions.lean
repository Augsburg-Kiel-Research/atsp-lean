/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSweep
public import ATSP.Runtime.EulerAllPairs
public import ATSP.Runtime.BlockTime
public import ATSP.Runtime.PathNormalize

/-! # Ordered shore lists and normalized walks for both relaxations -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 350000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Paths Prices.Compact

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ u, List (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {D S B : ∀ u, Finset (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {s t : ∀ u, Fin (n u)}

theorem at_height (hp : HasHeights e p) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) :
    HasVertices e (fun u => layer (p u) (s u) ((p u).height (s u) (t u))) :=
  hp.shore (t := s) (d := fun u => (p u).height (s u) (t u)) hs
    (hp.height (t := s) (v := t) hs ht)

theorem layers_time (ho : Scan e L (fun u => vertex (n u))) (hp : HasHeights e p) :
    HasShores e (fun u => ((L u).product (L u)).map fun q =>
      layer (p u) q.1 ((p u).height q.1 q.2)) := by
  let pairs := fun u => (L u).product (L u)
  let code := fun u (q : Fin (n u) × Fin (n u)) => (q.1.val,q.2.val)
  have h := Runs.item pairs e code
  have a : HasHeights (read pairs e code) (fun u => p u.w) := hp.capture
  refine (all_pairs_time ho).mapTo (J := fun u => Finset (Fin (n u)))
    (fun u q => layer (p u) q.1 ((p u).height q.1 q.2)) (fun u => pack (vertex (n u))) ?_
  exact at_height (e := read pairs e code) (p := fun u => p u.w)
    (s := fun u => u.item.1) (t := fun u => u.item.2) a h.fst h.snd

theorem positive_time (ho : Scan e L (fun u => vertex (n u))) (hp : HasHeights e p)
    (hb : HasVertices e B) :
    HasShores e (fun u => positiveList (L u) (p u) (B u)) := by
  let ys := fun u => ((L u).product (L u)).map fun q =>
    layer (p u) q.1 ((p u).height q.1 q.2)
  have h : Reach.HasFamily (read ys e (fun u => pack (vertex (n u))))
      (fun q => Reach.active (p q.w) (B q.w)) := (Reach.active_time hp hb).capture
  exact (layers_time ho hp).filter (fun u S => decide (S ∈ Reach.active (p u) (B u)))
    (h.mem (i := fun u => u.item) (Runs.item _ _ _))

theorem remaining_time (ho : Scan e L (fun u => vertex (n u))) (hp : HasHeights e p)
    (hb : HasVertices e B) (hs : HasVertices e S) :
    HasShores e (fun u => remaining (L u) (p u) (B u) (S u)) := by
  refine (positive_time ho hp hb).filter (fun u T => decide (Disjoint T (S u))) ?_
  exact Reach.disjoint_time
    (e := read (fun u => positiveList (L u) (p u) (B u)) e (fun u => pack (vertex (n u))))
    (D := fun q => q.item) (S := fun q => S q.w) (Runs.item _ _ _) hs.capture

theorem zero_time (ho : Scan e L (fun u => vertex (n u))) (hx : Reach.HasGraph e x)
    (hd : HasVertices e D) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) :
    Scan e (fun u => (shortest (L u) (x u) (D u) (fun _ _ => 0) (s u) (t u)).getD [])
      (fun u => vertex (n u)) := by
  apply (connect_time ho (primal_time hx.fst hx.snd) hd (.const []) hx.fst hs ht).congr
  intro u
  have h := zero_eq (f := vertex (n u)) (x := x u) (D := D u)
    (grid_primal (x u)) (packed_mem (vertex (n u)) (D u)) (L u) (s u) (t u)
  rw [Fintype.card_fin] at h
  exact h

theorem interval_time (ho : Scan e L (fun u => vertex (n u))) (hx : Reach.HasGraph e x)
    (hp : HasHeights e p) (hb : HasVertices e B) (hS : HasVertices e S)
    (hd : HasVertices e D) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) :
    Scan e (fun u => interval (L u) (x u) (p u) (B u) (S u) (D u) (s u) (t u))
      (fun u => vertex (n u)) :=
  normalize_time ho hx hd hs (zero_time ho hx hd hs ht) (remaining_time ho hp hb hS)

theorem terminal_time {a b : ∀ u, Fin (n u)} (ho : Scan e L (fun u => vertex (n u)))
    (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hb : HasVertices e (fun u => {a u,b u})) (hd : HasVertices e D)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) :
    Scan e (fun u => PathPack.interval (L u) (x u) (a u) (b u) (p u) (D u) (s u) (t u))
      (fun u => vertex (n u)) := by
  have path := numbered_time (x := x) (p := p) (B := fun u => {a u,b u})
    hx.fst ho hx.snd hd (hp.list hb) hs ht
  refine normalize_time ho hx hd hs ?_ (positive_time ho hp hb)
  apply (path.getD (.const [])).congr
  intro u
  dsimp only
  cases shortest (L u) (x u) (D u) (Sparse.edge (p u) {a u,b u}) (s u) (t u) <;> rfl

end ATSP.Runtime.EulerPaths
