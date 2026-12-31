/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GatePrices
public import ATSP.Runtime.EulerSparse
public import ATSP.Runtime.OwnerTime
public import ATSP.Runtime.GateTimeKeys

/-! # Exact shortest-path tables for pricing the three gate arrangements -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach EulerPaths Prices.Compact

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ u, Amount (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {B D : ∀ u, Finset (Fin (n u))} {s t : ∀ u, Fin (n u)}
    {L : ∀ u, List (Fin (n u))}

theorem charge_time (hn : Runs e n) (hb : Runs e (fun u => ledger (p u) (B u)))
    (hs : Runs e (fun u => (s u).val)) (hl : Runs e (fun u => (L u).map Fin.val)) :
    Runs e (fun u => Network.charge (Sparse.edge (p u) (B u)) (s u) (L u)) :=
  (EulerPaths.charge_time (toll_grid_time hn hb) hs hl).congr
    fun u => fee_map (f := vertex (n u)) (grid_toll (p u) (B u)) _ _

def distances {m : ℕ} (L : List (Fin m)) (a : Amount (Fin m)) (S T : Finset (Fin m)) (y : Point (Fin m)) :=
  Paths.dist L a T (Sparse.edge y S)

theorem dist_time (hx : HasGraph e x) (hb : Runs e (fun u => ledger (p u) (B u)))
    (ho : HasOrder e L) (hd : HasVertices e D) (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) :
    Runs e (fun u => distances (L u) (x u) (B u) (D u) (p u) (s u,t u)) := by
  have h := numbered_time (x := x) (D := D) (p := p) (B := B) (s := s) (t := t)
    hx.fst ho hx.snd hd hb hs ht
  apply charge_time (p := p) (B := B) (s := s) hx.fst hb hs
  apply (h.getD (.const [])).congr
  intro u
  cases Paths.shortest (L u) (x u) (D u) (Sparse.edge (p u) (B u))
    (s u) (t u) <;> rfl

theorem distances_time (hx : HasGraph e x) (hb : Runs e (fun u => ledger (p u) (B u)))
    (ho : HasOrder e L) (hd : HasVertices e D) :
    HasGraph e (fun u => distances (L u) (x u) (B u) (D u) (p u)) := by
  let l := fun u => items (Fin (n u) × Fin (n u))
  have hs := product (verts (n := n) hx.fst) (verts (n := n) hx.fst)
  let a := fun u => Prod.map (Fin.val (n := n u)) (Fin.val (n := n u))
  have hv := Runs.item l e a
  refine hx.fst.pair (Scan.map hs (fun u => distances (L u) (x u) (B u) (D u) (p u)) ?_)
  exact dist_time (Ω := Cursor l) (x := fun v => x v.w) (p := fun v => p v.w)
    (B := fun v => B v.w) (D := fun v => D v.w) (s := fun v => v.item.1) (t := fun v => v.item.2)
    hx.capture hb.capture ho.capture hd.capture hv.fst hv.snd

end ATSP.Runtime.GateTape
