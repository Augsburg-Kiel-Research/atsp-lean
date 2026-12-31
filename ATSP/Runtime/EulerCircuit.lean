/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitFinish
public import ATSP.Runtime.GateTimeRecords

/-! # The complete ordered package runner

This combines the ordered strip refinement, lower-bounded minimum-cost
circulation, gate placements, support paths, expanded Euler traversal and
shortcut. All are computed from the same package and seed as the tour
specification, including the exact choices made by the numbered flow solver.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Ordered
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled GateTape
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {p : ∀ u, Prices.Compact.Point (Fin (n u))}
    {w : ∀ u, Fin (l u) → Node (x u) (Prices.Compact.prices (p u) (B u))}
    {G : ∀ u, Control (w u) (D u)} {s t : Ω → ℚ} {Q : Ω → Finset ℚ}
    {r : ∀ u, Fin (l u) → Line}
    {P : ∀ u, Package (G u) (Q u) (s u) (t u) (r u)}
    {L seed : ∀ u, List (Fin (n u))} {root start : ∀ u, Fin (n u)}

theorem Package.run_time (full : ∀ u i, i ∈ L u)
    (bound : ∀ u a, x u a ≤ (Capacity.cap (Fintype.card (Fin (n u))) : ℚ))
    (scale : ∀ u, s u ≤ 3) (hl : HasOrder e L) (hx : HasGraph e x)
    (hp : Runs e (fun u => ledger (p u) (B u))) (hg : HasRecords e G)
    (hs : Runs e s) (ha : Runs e (fun u => package (P u)))
    (hr : Runs e (fun u => (root u).val)) (hu : Runs e (fun u => (start u).val))
    (hw : HasOrder e seed) :
    HasOrder e (fun u => (P u).run (L u) (full u) (Sparse.edge_eq (p u) (B u))
      (root u) (start u) (seed u)) := by
  let z : Ω → EulerCircuit.Task := fun u =>
    ⟨n u,l u,L u,full u,x u,p u,B u,w u,s u,t u,(P u).D,(P u).a,bound u,scale u⟩
  let I := fun u => List.finRange (l u)
  have hi := Runs.item I e (fun _ => Fin.val)
  have hn := record_time (Ω := Cursor I) (G := fun v => G v.w)
    (I := fun v => v.item) hg.capture hi
  have nodes := Scan.map (GateTape.verts (n := l) (count_time hg)) (fun u => (z u).node)
    (hn.snd.fst.pair hn.snd.snd.snd.snd)
  have h : EulerCircuit.Readable e z :=
    ((hx.fst.pair hl).pair (hx.snd.pair hp)).pair (((count_time hg).pair hs).pair (ha.pair nodes))
  exact EulerCircuit.tour_time (z := z) (r := root) (u := start) (l := seed) h hr hu hw

end ATSP.Runtime.Ordered
