/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeClear
public import ATSP.Runtime.ReturnTimeBaseline

/-! # Exact prices for all ordinary regional choices -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine Local Gate Deletion Scaled Scale
open Pricing (number)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I : ∀ u, Fin (l u)} {Q : Ω → Finset ℚ}
    {L : ∀u, List (V (n u))} {book : Ω → Pricing.Ledger}
    {edge : ∀u,V (n u) → V (n u) → ℚ}

theorem tolls_time {s : ∀u, V (n u)} (hn : Runs e n) (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hs : Runs e (fun u => vertex (n u) (s u))) (hl : HasOrder e L) :
    Runs e (fun u => Network.charge (edge u) (s u) (L u)) :=
  (EulerPaths.charge_time (EulerPaths.toll_grid_time (hn.plus (.const 1)) hb) hs hl).congr
    fun u => EulerPaths.fee_map (f := vertex (n u))
      (fun i j => (grid_cost _ i j).trans (he u i j)) (s u) (L u)

theorem ordinaryRates_time (o : Bool) (ho : HasOrder e L) (hx : HasGraph e x) (hb : Runs e book)
    (he : ∀u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hg : HasRecords e G) (hq : HasSet e (fun _ => number) Q)
    (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => Return.ordinaryRates (L u) (edge u) (G u) (I u) (Q u) o) := by
  have hh := readRecord hg hi
  have h := hh.snd.snd.snd.snd
  have hc := tolls_time (s := fun u => (w u (I u)).i) (L := fun u => (w u (I u)).l)
    hx.fst hb he h.fst h.snd.snd
  have hk := dist_time (s := fun u => (w u (I u)).i) (t := fun u => (w u (I u)).j)
    (D := fun u => (w u (I u)).zone) ho hx hh.snd.fst hb he h.fst h.snd.fst
  have m := masses_time o hx hg hi
  exact GateTape.usual_time hc hk m.1 m.2 hq (activation_time o hx hg hq hi)

theorem ordinary_fees_time (ho : HasOrder e L) (hx : HasGraph e x) (hb : Runs e book)
    (he : ∀u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hg : HasRecords e G) :
    GateTape.FeesTime e (fun u => Return.ordinaryRates (L u) (edge u) (G u)) := by
  intro Γ C _ z r T o hz ht
  let M := fun y => List.finRange (l (r y))
  let a := fun y (i : Fin (l (r y))) => i.val
  have h := GateTape.verts (n := fun y => l (r y)) ((countRecords hg).base (p := r) hz)
  let f := fun y : Cursor M => r y.w
  have hf : Runs (read M z a) (fun u => e (f u)) := hz.capture (l := M) (a := a)
  exact h.map (fun y i => Return.ordinaryRates (L (r y)) (edge (r y)) (G (r y)) i (T y) o)
    (ordinaryRates_time (e := read M z a) (G := fun y => G (f y)) (L := fun y => L (f y))
      (edge := fun y => edge (f y)) (Q := fun y => T y.w) (I := fun y => y.item)
      o (ho.base (p := f) hf) (hx.base (p := f) hf) (hb.base (p := f) hf) (fun y => he (f y))
      (hg.base (p := f) hf) ht.capture (Runs.item _ _ _))

end ATSP.Runtime.OptionTape
