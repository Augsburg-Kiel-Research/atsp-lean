/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeRecords
public import ATSP.Runtime.SolveTour

/-! # Computing the gate package from recorded walks, prices and a single pattern -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled Prices.Compact

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Point (Fin (n u))} {w : ∀ u, Fin (l u) → Node (x u) (prices (p u) (B u))}
    {G : ∀ u, Control (w u) (D u)} {I : ∀ u, Fin (l u)}
    {s t : Ω → ℚ} {Q : Ω → Finset ℚ} {r : ∀ u, Fin (l u) → Line}
    {c : ∀ u, DirectedMetric (Fin (n u))} {π : ∀ u, Fin (n u) → ℚ}
    {L : ∀ u, List (Fin (n u))}

theorem fee_time
    (hs : Runs e s)
    (hf : Scan e (fun u => List.finRange (l u)) (fun u i => r u i (Q u)))
    (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => evalAt (r u (I u)) (Q u) (s u)) := by
  have h : Runs e (fun u => r u (I u) (Q u)) :=
    (hf.get hi (fun _ => by simp)).congr fun _ => by simp
  exact h.fst.add (hs.mul h.snd)

theorem nodes_time
    (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B) (ho : Reach.HasOrder e L)
    (hg : HasRecords e G)
    (hs : Runs e s) (ht : Runs e t)
    (hf : Scan e (fun u => List.finRange (l u)) (fun u i => r u i (Q u))) :
    Runs e (fun u => nodes (w u) (fun i => data (L u) (Sparse.edge (p u) (B u)) (w u i))
      (r u) (Q u) (s u) (t u)) := by
  let V := fun u => List.finRange (l u)
  have hi := Runs.item V e (fun _ => Fin.val)
  have hr := record_time (Ω := Cursor V) (G := fun v => G v.w)
    (I := fun v => v.item) hg.capture hi
  have hw := hr.snd.snd.snd.snd
  have hd := data_time (Ω := Cursor V) (H := fun v => w v.w v.item)
    (p := fun v => p v.w) (B := fun v => B v.w) (L := fun v => L v.w)
    hx.capture (hp.list hb).capture ho.capture hr.snd.fst hw.fst hw.snd.fst hw.snd.snd
  have he := fee_time (Ω := Cursor V) (I := fun v => v.item)
    (r := fun v => r v.w) (Q := fun v => Q v.w) hs.capture hf.capture hi
  refine Scan.map (verts (n := l) (count_time hg)) _ ?_
  exact hx.capture.pair (hd.pair (hr.snd.fst.pair (hw.fst.pair
    (hw.snd.fst.pair (hs.capture.pair (ht.capture.pair he))))))

theorem from_records (full : ∀ u i, i ∈ L u)
    (v : ∀ u, ValidPattern (G u) (Q u) (s u) (t u))
    (sys : ∀ u, Prices.System 0 (Prices.arcCost (c u)) (x u) (prices (p u) (B u)) (π u))
    (hr : ∀ u i, Oriented (G u) i (r u i))
    (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B) (ho : Reach.HasOrder e L)
    (hg : HasRecords e G)
    (hq : HasSet e (fun _ => number) Q)
    (hs : Runs e s) (ht : Runs e t)
    (hf : Scan e (fun u => List.finRange (l u)) (fun u i => r u i (Q u))) :
    Runs e (fun u => package (Gate.factory (Gate.solver BoxLP.standard) (full u)
      (Sparse.edge_eq (p u) (B u)) (sys u) (hr u) (v u))) :=
  factory_time full (fun u => Sparse.edge_eq (p u) (B u)) v sys hr
    (schedule_time hx.fst hg) (nodes_time hx hp hb ho hg hs ht hf) hq

end ATSP.Runtime.GateTape
