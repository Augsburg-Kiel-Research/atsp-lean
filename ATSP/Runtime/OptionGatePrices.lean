/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeDistance
public import ATSP.Runtime.GatePrices

/-! # Pricing shortest paths through the return vertex -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open ATSP.Machine
open OptionTape
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ u, Amount (V (n u))} {book : Ω → Pricing.Ledger}
    {edge : ∀ u, V (n u) → V (n u) → ℚ}
    {D : ∀ u, Finset (V (n u))} {s t : ∀ u, V (n u)}
    {L : ∀ u, List (V (n u))}

theorem charge_time (hn : Runs e n) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hs : Runs e (fun u => vertex (n u) (s u))) (hl : HasOrder e L) :
    Runs e (fun u => Network.charge (edge u) (s u) (L u)) :=
  (EulerPaths.charge_time (EulerPaths.toll_grid_time (hn.plus (.const 1)) hb) hs hl).congr
    fun u => EulerPaths.fee_map (f := vertex (n u))
      (fun i j => (grid_cost _ i j).trans (he u i j)) _ _

theorem table_time {a : ∀ u, Amount (V (n u))} (hn : Runs e n)
    (h : Runs (read (fun u => (order (n u)).product (order (n u))) e (fun _ => arc))
      (fun v => a v.w v.item)) :
    HasGraph e a := by
  refine hn.pair ?_
  apply (Scan.map (Scan.product (order_time hn) (order_time hn)) a h).congr
  intro u
  exact (vector_list _).symm

theorem distances_time (hx : HasGraph e x) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (ho : HasOrder e L) (hd : HasVertices e D) :
    HasGraph e (fun u => Paths.dist (L u) (x u) (D u) (edge u)) := by
  let l := fun u => (order (n u)).product (order (n u))
  have hv := Runs.item l e (fun _ => arc)
  refine table_time hx.fst ?_
  exact dist_time (Ω := Cursor l) (x := fun v => x v.w) (edge := fun v => edge v.w)
    (D := fun v => D v.w) (s := fun v => v.item.1) (t := fun v => v.item.2)
    ho.capture hx.capture hd.capture hb.capture (fun v => he v.w) hv.fst hv.snd

end ATSP.Runtime.OptionGate
