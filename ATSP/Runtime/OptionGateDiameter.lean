/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGatePrices
public import ATSP.Runtime.GateTimeDiameter

/-! # Computing gate matrices, diameters and arm bounds -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open ATSP.Machine
open OptionTape
open Deletion

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ u, Amount (V (n u))} {book : Ω → Pricing.Ledger}
    {edge : ∀ u, V (n u) → V (n u) → ℚ}
    {D : ∀ u, Finset (V (n u))} {s t : ∀ u, V (n u)}
    {L : ∀ u, List (V (n u))}

theorem maximum_time (hx : HasGraph e x) (ho : HasOrder e L) (hd : HasVertices e D) :
    Runs e (fun u => Gate.maximum (L u) (D u) (x u)) := by
  let r := fun u => Paths.pairs (L u) (D u)
  have hq := Runs.item r e (fun _ => arc)
  have y : Scan e r x := (inside_pairs ho hd).map x
    (flow_time (a := fun u : Cursor r => x u.w) (i := fun u => u.item.1) (j := fun u => u.item.2)
      hx.capture hq.fst hq.snd)
  apply ((y.maxRecord x (Runs.item _ _ _)).getD (.const 0)).congr
  intro u
  rw [Gate.maximum,← EulerPaths.minimum]
  simp [r]

theorem arms_time (hx : HasGraph e x) (ho : HasOrder e L) (hd : HasVertices e D)
    (hs : Runs e (fun u => vertex (n u) (s u))) (ht : Runs e (fun u => vertex (n u) (t u))) :
    Runs e (fun u => Gate.maximum (L u) (D u)
      (fun a => x u (a.1,s u) + x u (t u,a.2))) := by
  let l := fun u => (order (n u)).product (order (n u))
  have j := Runs.item l e (fun _ => arc)
  have g : HasGraph (read l e (fun _ => arc)) (fun v => x v.w) := hx.capture
  refine maximum_time (x := fun u a => x u (a.1,s u) + x u (t u,a.2))
    (table_time hx.fst ?_) ho hd
  exact (flow_time (Ω := Cursor l) (i := fun v => v.item.1) (j := fun v => s v.w) g j.fst hs.capture).add
    (flow_time (Ω := Cursor l) (i := fun v => t v.w) (j := fun v => v.item.2) g ht.capture j.snd)

def matrix {m : ℕ} (d : Gate.Data (V m)) :=
  ((m,vector (Function.uncurry d.d)),d.diam,d.arms,d.cost)

theorem data_time {B : ∀ u, Finset (V (n u))} {y : ∀ u, Prices.Shore (B u) → ℚ}
    {H : ∀ u, Node (x u) (y u)}
    (hx : HasGraph e x) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (ho : HasOrder e L) (hd : HasVertices e (fun u => (H u).zone))
    (hi : Runs e (fun u => vertex (n u) (H u).i)) (hj : Runs e (fun u => vertex (n u) (H u).j))
    (hl : HasOrder e (fun u => (H u).l)) :
    Runs e (fun u => matrix (Gate.data (L u) (edge u) (H u))) := by
  have h := distances_time hx hb he ho hd
  exact h.pair ((maximum_time h ho hd).pair
    ((arms_time h ho hd hi hj).pair (charge_time hx.fst hb he hi hl)))

end ATSP.Runtime.OptionGate
