/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimePrices

/-! # Diameter and maximum pair of arms, including the zero-cost case -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach EulerPaths Prices.Compact Deletion

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ u, Amount (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {B D : ∀ u, Finset (Fin (n u))} {s t : ∀ u, Fin (n u)}
    {L : ∀ u, List (Fin (n u))}

theorem pairs_time (ho : HasOrder e L) :
    Scan e (fun u => (L u).product (L u)) (fun u => Prod.map (vertex (n u)) (vertex (n u))) := by
  apply ho.bind (fun u i => (L u).map fun j => (i,j))
  have g : HasOrder (read L e (fun u => vertex (n u))) (fun u => L u.w) := ho.capture
  exact g.mapTo (fun u j => (u.item,j)) _ ((Runs.item _ _ _).capture.pair (Runs.item _ _ _))

theorem maximum_time (hx : HasGraph e x) (ho : HasOrder e L) (hd : HasVertices e D) :
    Runs e (fun u => Gate.maximum (L u) (D u) (x u)) := by
  let l := fun u => (L u).product (L u)
  let a := fun u => Prod.map (Fin.val (n := n u)) (Fin.val (n := n u))
  have hs : Scan e l a := pairs_time ho
  have ht := Runs.item l e a
  have hc : HasVertices (read l e a) (fun u => D u.w) := hd.capture
  have hp := hs.filter (fun u v => decide (v.1 ∈ D u ∧ v.2 ∈ D u))
    ((hc.mem (i := fun u => u.item.1) ht.fst).conj
      (hc.mem (i := fun u => u.item.2) ht.snd))
  let r := fun u => Paths.pairs (L u) (D u)
  have hq := Runs.item r e a
  have y : Scan e r x := hp.map x
    (flow_time (a := fun u : Cursor r => x u.w) (u := fun u => u.item.1) (v := fun u => u.item.2)
      hx.capture hq.fst hq.snd)
  apply ((y.maxRecord x (Runs.item _ _ _)).getD (.const 0)).congr
  intro u
  rw [Gate.maximum,← EulerPaths.minimum]
  simp [r]

theorem arms_time (hx : HasGraph e x) (ho : HasOrder e L) (hd : HasVertices e D)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) :
    Runs e (fun u => Gate.maximum (L u) (D u)
      (fun a => x u (a.1,s u) + x u (t u,a.2))) := by
  let l := fun u => items (Fin (n u) × Fin (n u))
  have h := product (verts (n := n) hx.fst) (verts (n := n) hx.fst)
  let a := fun u => Prod.map (Fin.val (n := n u)) (Fin.val (n := n u))
  have j := Runs.item l e a
  have g : HasGraph (read l e a) (fun v => x v.w) := hx.capture
  refine maximum_time (x := fun u a => x u (a.1,s u) + x u (t u,a.2))
    (hx.fst.pair (Scan.map h _ ?_)) ho hd
  exact (flow_time (Ω := Cursor l) (u := fun v => v.item.1) (v := fun v => s v.w) g j.fst hs.capture).add
    (flow_time (Ω := Cursor l) (u := fun v => t v.w) (v := fun v => v.item.2) g ht.capture j.snd)

def matrix {m : ℕ} (d : Gate.Data (Fin m)) :=
  ((m,Flat.vector (Function.uncurry d.d)),d.diam,d.arms,d.cost)

theorem data_time {H : ∀ u, Node (x u) (prices (p u) (B u))}
    (hx : HasGraph e x) (hb : Runs e (fun u => ledger (p u) (B u)))
    (ho : HasOrder e L) (hd : HasVertices e (fun u => (H u).zone))
    (hi : Runs e (fun u => (H u).i.val)) (hj : Runs e (fun u => (H u).j.val))
    (hl : Runs e (fun u => (H u).l.map Fin.val)) :
    Runs e (fun u => matrix (Gate.data (L u) (Sparse.edge (p u) (B u)) (H u))) := by
  have h := distances_time hx hb ho hd
  exact h.pair ((maximum_time h ho hd).pair
    ((arms_time h ho hd hi hj).pair (charge_time hx.fst hb hi hl)))

end ATSP.Runtime.GateTape
