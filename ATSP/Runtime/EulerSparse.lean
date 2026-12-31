/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerGrid
public import ATSP.Runtime.TollTime

/-!
# Shortest walks from the primal vector and sparse prices

The interface uses the same numbered vertices and arrays as the initial
LP. Neither the edge costs nor a table of walks need be provided as input.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Prices.Compact

theorem grid_toll {n : ℕ} (p : Point (Fin n)) (B : Finset (Fin n)) (i j : Fin n) :
    fee (grid n (tollAt (ledger p B))) (vertex n i) (vertex n j) = Sparse.edge p B i j := by
  rw [Sparse.edge_eq]
  exact (grid_value _ i j).trans (tollAt_eq p B i j)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {book : Ω → Pricing.Ledger} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {B D : ∀ u, Finset (Fin (n u))}
    {order : ∀ u, List (Fin (n u))} {s t : ∀ u, Fin (n u)}

theorem toll_grid_time (hn : Runs e n) (hb : Runs e book) :
    Runs e (fun u => grid (n u) (tollAt (book u))) :=
  grid_time hn (toll_time hb.capture Runs.slot.fst Runs.slot.snd)

theorem fin_order (hn : Runs e n) :
    Scan e (fun u => List.finRange (n u)) (fun u => vertex (n u)) := by
  apply hn.range.congr
  intro u
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [vertex]

theorem numbered_time (hn : Runs e n) (ho : Scan e order (fun u => vertex (n u)))
    (hx : Runs e (fun u => Flat.vector (x u))) (hd : HasVertices e D)
    (hb : Runs e (fun u => ledger (p u) (B u))) (hs : Runs e (fun u => (s u).val))
    (ht : Runs e (fun u => (t u).val)) :
    Runs e (fun u => (Paths.shortest (order u) (x u) (D u) (Sparse.edge (p u) (B u))
      (s u) (t u)).map (List.map Fin.val)) := by
  have hc : Runs e (fun u => Fintype.card (Fin (n u))) :=
    hn.congr (fun _ => (Fintype.card_fin _).symm)
  exact shortest_time (V := fun u => Fin (n u)) (f := fun u => vertex (n u))
    (xs := order) (x := x) (reg := D) (c := fun u => Sparse.edge (p u) (B u))
    (u := s) (v := t) ho (primal_time hn hx) hd (toll_grid_time hn hb) hs ht hc
    (fun u => grid_primal (x u)) (fun u => packed_mem (vertex (n u)) (D u))
    (fun u => grid_toll (p u) (B u))

end ATSP.Runtime.EulerPaths
