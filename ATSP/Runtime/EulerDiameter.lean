/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerAllPairs
public import ATSP.Runtime.EulerLoad
public import ATSP.Runtime.Walk

/-! # Exact diameter and its first maximizing pair in the supplied order -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Reach Prices.Compact

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ u, List (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {D B : ∀ u, Finset (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {s t : ∀ u, Fin (n u)}

def arc {m : ℕ} (a : Fin m × Fin m) := (a.1.val,a.2.val)

theorem inside_pairs (ho : Scan e L (fun u => vertex (n u))) (hd : HasVertices e D) :
    Scan e (fun u => Paths.pairs (L u) (D u)) (fun _ => arc) := by
  let ys := fun u => (L u).product (L u)
  have h : HasVertices (read ys e (fun _ => arc)) (fun t => D t.w) := hd.capture
  have i := Runs.item ys e (fun _ => arc)
  exact (all_pairs_time ho).filter (fun u q => decide (q.1 ∈ D u ∧ q.2 ∈ D u))
    ((h.mem (i := fun u => u.item.1) i.fst).conj (h.mem (i := fun u => u.item.2) i.snd))

theorem dist_time (ho : Scan e L (fun u => vertex (n u))) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e (fun u => ledger (p u) (B u)))
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) :
    Runs e (fun u => Paths.dist (L u) (x u) (D u) (Sparse.edge (p u) (B u)) (s u,t u)) := by
  let path := fun u =>
    (Paths.shortest (L u) (x u) (D u) (Sparse.edge (p u) (B u)) (s u) (t u)).getD []
  have h := numbered_time (x := x) (p := p) (B := B) hx.fst ho hx.snd hd hb hs ht
  have hp : Scan e path (fun u => vertex (n u)) := by
    apply (h.getD (.const [])).congr
    intro u
    unfold path
    cases Paths.shortest (L u) (x u) (D u) (Sparse.edge (p u) (B u)) (s u) (t u) <;> rfl
  exact (charge_time (toll_grid_time hx.fst hb) hs hp).congr
    (fun u => fee_map (f := vertex (n u)) (grid_toll (p u) (B u)) (s u) (path u))

theorem farthest_time (ho : Scan e L (fun u => vertex (n u))) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e (fun u => ledger (p u) (B u))) :
    Runs e (fun u => (Paths.farthest (L u) (x u) (D u) (Sparse.edge (p u) (B u))).map arc) := by
  let ys := fun u => Paths.pairs (L u) (D u)
  let a := fun u => Paths.dist (L u) (x u) (D u) (Sparse.edge (p u) (B u))
  have i := Runs.item ys e (fun _ => arc)
  have d := dist_time (e := read ys e (fun _ => arc)) (L := fun q => L q.w)
    (x := fun q => x q.w) (D := fun q => D q.w) (p := fun q => p q.w) (B := fun q => B q.w)
    (s := fun q => q.item.1) (t := fun q => q.item.2)
    ho.capture hx.capture hd.capture hb.capture i.fst i.snd
  apply ((inside_pairs ho hd).maxRecord (fun u q => - -a u q) d.neg.neg).congr
  intro u
  rw [minimum]
  rfl

theorem chosen_pair (ho : Scan e L (fun u => vertex (n u))) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e (fun u => ledger (p u) (B u)))
    (hs : Runs e (fun u => (s u).val)) :
    Runs e (fun u => arc ((Paths.farthest (L u) (x u) (D u) (Sparse.edge (p u) (B u))).getD
      (s u,s u))) := by
  apply ((farthest_time (p := p) (B := B) ho hx hd hb).getD (hs.pair hs)).congr
  intro u
  cases Paths.farthest (L u) (x u) (D u) (Sparse.edge (p u) (B u)) <;> rfl

theorem level_time (ho : Scan e L (fun u => vertex (n u))) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e (fun u => ledger (p u) (B u)))
    (hs : Runs e (fun u => (s u).val)) :
    Runs e (fun u => Paths.level (L u) (x u) (D u) (Sparse.edge (p u) (B u))) := by
  let a := fun u => Paths.farthest (L u) (x u) (D u) (Sparse.edge (p u) (B u))
  let q := fun u => (a u).getD (s u,s u)
  have h := farthest_time (p := p) (B := B) ho hx hd hb
  have k := chosen_pair (p := p) (B := B) ho hx hd hb hs
  have d := dist_time (p := p) (B := B) (s := fun u => (q u).1) (t := fun u => (q u).2)
    ho hx hd hb k.fst k.snd
  apply ((h.equal (.const none)).branch (.const 0) d).congr
  intro u
  unfold q a Paths.level
  cases Paths.farthest (L u) (x u) (D u) (Sparse.edge (p u) (B u)) <;> simp

end ATSP.Runtime.EulerPaths
