/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateFactory
public import ATSP.Runtime.OptionGateRecords
public import ATSP.Runtime.GateTimeSchedule

/-! # Instantiating local gate programs with marked path prices -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open ATSP.Machine
open OptionTape
open Local Gate Deletion Scaled
open Pricing (number)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {book : Ω → Pricing.Ledger} {edge : ∀ u, V (n u) → V (n u) → ℚ}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I : ∀ u, Fin (l u)}
    {s t : Ω → ℚ} {Q : Ω → Finset ℚ} {r : ∀ u, Fin (l u) → Line}
    {c : ∀ u, DirectedMetric (V (n u))} {π : ∀ u, V (n u) → ℚ}
    {L : ∀ u, List (V (n u))}

theorem nodes_time
    (hx : HasGraph e x) (hb : Runs e book)
    (htoll : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (ho : HasOrder e L)
    (hg : HasRecords e G)
    (hs : Runs e s) (ht : Runs e t)
    (hf : Scan e (fun u => List.finRange (l u)) (fun u i => r u i (Q u))) :
    Runs e (fun u => nodes (w u) (fun i => data (L u) (edge u) (w u i))
      (r u) (Q u) (s u) (t u)) := by
  let V := fun u => List.finRange (l u)
  have hi := Runs.item V e (fun _ => Fin.val)
  have hr := record_time (Ω := Cursor V) (G := fun v => G v.w)
    (I := fun v => v.item) hg.capture hi
  have hw := hr.snd.snd.snd.snd
  have hd := data_time (Ω := Cursor V) (H := fun v => w v.w v.item)
    (edge := fun v => edge v.w) (L := fun v => L v.w)
    hx.capture hb.capture (fun v => htoll v.w) ho.capture hr.snd.fst hw.fst hw.snd.fst hw.snd.snd
  have he := GateTape.fee_time (Ω := Cursor V) (I := fun v => v.item)
    (r := fun v => r v.w) (Q := fun v => Q v.w) hs.capture hf.capture hi
  refine Scan.map (GateTape.verts (n := l) (count_time hg)) _ ?_
  exact hx.capture.pair (hd.pair (hr.snd.fst.pair (hw.fst.pair
    (hw.snd.fst.pair (hs.capture.pair (ht.capture.pair he))))))

theorem from_records (full : ∀ u i, i ∈ L u)
    (hedge : ∀ u, edge u = ATSP.Path.toll (y u))
    (v : ∀ u, ValidPattern (G u) (Q u) (s u) (t u))
    (sys : ∀ u, Prices.System 0 (Prices.arcCost (c u)) (x u) (y u) (π u))
    (hr : ∀ u i, Oriented (G u) i (r u i))
    (hx : HasGraph e x) (hb : Runs e book)
    (htoll : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (ho : HasOrder e L)
    (hg : HasRecords e G)
    (hq : HasSet e (fun _ => number) Q)
    (hs : Runs e s) (ht : Runs e t)
    (hf : Scan e (fun u => List.finRange (l u)) (fun u i => r u i (Q u))) :
    Runs e (fun u => package (Gate.factory (Gate.solver BoxLP.standard) (full u)
      (hedge u) (sys u) (hr u) (v u))) :=
  factory_time full hedge v sys hr
    (schedule_time hx.fst hg) (nodes_time hx hb htoll ho hg hs ht hf) hq

end ATSP.Runtime.OptionGate
