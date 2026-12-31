/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerDiameter
public import ATSP.Runtime.EulerSweep
public import ATSP.Runtime.OptionGraph

/-! # Exact shortest support walks and diameters on the subdivided graph -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine EulerPaths

theorem grid_cost {m : ℕ} (g : ℕ → ℕ → ℚ) (i j : V m) :
    value (grid (m+1) g) (vertex m i,vertex m j) = g (vertex m i) (vertex m j) := by
  rw [← equiv_val,← equiv_val]
  exact grid_value _ _ _

theorem grid_flow {m : ℕ} (x : Amount (V m)) (i j : V m) :
    value (grid (m+1) (Pricing.val (m+1) (vector x))) (vertex m i,vertex m j) = x (i,j) :=
  (grid_cost _ i j).trans (val_vector _ i j)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀u, List (V (n u))} {s t : ∀u,V (n u)} {x : ∀u,Amount (V (n u))}
    {D : ∀u,Finset (V (n u))} {book : Ω → Pricing.Ledger}
    {edge : ∀u,V (n u) → V (n u) → ℚ}

theorem zero_time (ho : HasOrder e L) (hx : HasGraph e x) (hd : HasVertices e D)
    (hs : Runs e (fun u => vertex (n u) (s u))) (ht : Runs e (fun u => vertex (n u) (t u))) :
    HasOrder e (fun u => (Paths.shortest (L u) (x u) (D u) (fun _ _ => 0) (s u) (t u)).getD []) := by
  have hn := hx.fst.plus (.const 1)
  apply (connect_time ho (primal_time hn hx.snd) hd (.const []) hn hs ht).congr
  intro u
  have h := zero_eq (f := vertex (n u)) (x := x u) (D := D u)
    (grid_flow (x u)) (packed_mem (vertex (n u)) (D u)) (L u) (s u) (t u)
  rw [Fintype.card_option,Fintype.card_fin] at h
  exact h

theorem numbered_path (ho : HasOrder e L) (hx : HasGraph e x) (hd : HasVertices e D)
    (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hs : Runs e (fun u => vertex (n u) (s u))) (ht : Runs e (fun u => vertex (n u) (t u))) :
    Runs e (fun u => (Paths.shortest (L u) (x u) (D u) (edge u)
      (s u) (t u)).map (List.map (vertex (n u)))) := by
  have hn := hx.fst.plus (.const 1)
  have hc : Runs e (fun u => Fintype.card (V (n u))) :=
    hn.congr (fun _ => by rw [Fintype.card_option,Fintype.card_fin])
  exact shortest_time (V := fun u => V (n u)) (f := fun u => vertex (n u))
    (xs := L) (x := x) (reg := D) (c := edge)
    (u := s) (v := t) ho (primal_time hn hx.snd) hd (toll_grid_time hn hb) hs ht hc
    (fun u => grid_flow (x u)) (fun u => packed_mem (vertex (n u)) (D u))
    (fun u i j => (grid_cost _ i j).trans (he u i j))

def arc {m : ℕ} (a : V m × V m) := (vertex m a.1,vertex m a.2)

theorem inside_pairs (ho : HasOrder e L) (hd : HasVertices e D) :
    Scan e (fun u => Paths.pairs (L u) (D u)) (fun _ => arc) := by
  let ys := fun u => (L u).product (L u)
  have h : HasVertices (read ys e (fun _ => arc)) (fun t => D t.w) := hd.capture
  have i := Runs.item ys e (fun _ => arc)
  exact (Scan.product ho ho).filter (fun u q => decide (q.1 ∈ D u ∧ q.2 ∈ D u))
    ((h.mem (i := fun u => u.item.1) i.fst).conj (h.mem (i := fun u => u.item.2) i.snd))

theorem dist_time (ho : HasOrder e L) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hs : Runs e (fun u => vertex (n u) (s u))) (ht : Runs e (fun u => vertex (n u) (t u))) :
    Runs e (fun u => Paths.dist (L u) (x u) (D u) (edge u) (s u,t u)) := by
  let path := fun u =>
    (Paths.shortest (L u) (x u) (D u) (edge u) (s u) (t u)).getD []
  have h := numbered_path ho hx hd hb he hs ht
  have hp : Scan e path (fun u => vertex (n u)) := by
    apply (h.getD (.const [])).congr
    intro u
    unfold path
    cases Paths.shortest (L u) (x u) (D u) (edge u) (s u) (t u) <;> rfl
  exact (charge_time (toll_grid_time (hx.fst.plus (.const 1)) hb) hs hp).congr
    (fun u => fee_map (f := vertex (n u)) (fun i j => (grid_cost _ i j).trans (he u i j)) (s u) (path u))

theorem farthest_time (ho : HasOrder e L) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j) :
    Runs e (fun u => (Paths.farthest (L u) (x u) (D u) (edge u)).map arc) := by
  let ys := fun u => Paths.pairs (L u) (D u)
  let a := fun u => Paths.dist (L u) (x u) (D u) (edge u)
  have i := Runs.item ys e (fun _ => arc)
  have d := dist_time (e := read ys e (fun _ => arc)) (L := fun q => L q.w)
    (x := fun q => x q.w) (D := fun q => D q.w) (edge := fun q => edge q.w) (book := fun q => book q.w)
    (s := fun q => q.item.1) (t := fun q => q.item.2)
    ho.capture hx.capture hd.capture hb.capture (fun q => he q.w) i.fst i.snd
  apply ((inside_pairs ho hd).maxRecord (fun u q => - -a u q) d.neg.neg).congr
  intro u
  rw [minimum]
  rfl

theorem chosen_pair (ho : HasOrder e L) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hs : Runs e (fun u => vertex (n u) (s u))) :
    Runs e (fun u => arc ((Paths.farthest (L u) (x u) (D u) (edge u)).getD
      (s u,s u))) := by
  apply ((farthest_time ho hx hd hb he).getD (hs.pair hs)).congr
  intro u
  cases Paths.farthest (L u) (x u) (D u) (edge u) <;> rfl

theorem level_time (ho : HasOrder e L) (hx : HasGraph e x)
    (hd : HasVertices e D) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hs : Runs e (fun u => vertex (n u) (s u))) :
    Runs e (fun u => Paths.level (L u) (x u) (D u) (edge u)) := by
  let a := fun u => Paths.farthest (L u) (x u) (D u) (edge u)
  let q := fun u => (a u).getD (s u,s u)
  have h := farthest_time ho hx hd hb he
  have k := chosen_pair ho hx hd hb he hs
  have d := dist_time (s := fun u => (q u).1) (t := fun u => (q u).2)
    ho hx hd hb he k.fst k.snd
  apply ((h.equal (.const none)).branch (.const 0) d).congr
  intro u
  unfold q a Paths.level
  cases Paths.farthest (L u) (x u) (D u) (edge u) <;> simp

end ATSP.Runtime.OptionTape
