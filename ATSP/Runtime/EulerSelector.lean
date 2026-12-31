/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCall
public import ATSP.Runtime.EulerRegions

/-!
# Wrapping a special walk selector as a full deletion selector

Only the special walk is supplied as a polynomial procedure. The ordinary
walk, the high-load tests in both orientations and the switch between the
two cases are compiled here. The hypotheses on the graph and LP tables
remain fixed across all calls in the adaptive journal.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open ATSP.Machine Pricing Reach Prices.Compact EulerPaths

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀ u, List (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {S T B : ∀ u, Finset (Fin (n u))} {p : ∀ u, Point (Fin (n u))}
    {r : ∀ u, Fin (n u)} {special : ∀ u, Picker (Fin (n u))}

theorem ordinary_time (hr : Runs e (fun u => (r u).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B)
    (hs : HasVertices e S) (ht : HasVertices e T) :
    Runs e (fun u => describe (ordinary (r u) (L u) (x u) (p u) (B u) (S u) (T u))) := by
  let a := fun u => Paths.farthest (L u) (x u) (T u) (Sparse.edge (p u) (B u))
  let q := fun u => (a u).getD (r u,r u)
  have book := hp.list hb
  have h := farthest_time (p := p) (B := B) ho hx ht book
  have k := chosen_pair (p := p) (B := B) ho hx ht book hr
  have l := interval_time (s := fun u => (q u).1) (t := fun u => (q u).2)
    ho hx hp hb hs ht k.fst k.snd
  apply ((h.equal (.const none)).branch (hr.pair (hr.pair (.const [])))
    (k.fst.pair (k.snd.pair l))).congr
  intro u
  unfold q a ordinary
  dsimp only
  cases Paths.farthest (L u) (x u) (T u) (Sparse.edge (p u) (B u)) with
  | none => simp [describe]
  | some ij => rcases ij with ⟨i,j⟩; simp [describe,arc,vertex]

theorem pick_time (hr : Runs e (fun u => (r u).val))
    (ho : HasOrder e L) (hx : HasGraph e x) (hp : HasHeights e p) (hb : HasVertices e B)
    (hk : PickerTime e special) :
    PickerTime e (fun u => pick (r u) (L u) (x u) (p u) (B u) (special u)) := by
  intro Γ D inst z f U V q b hz hu hv hq h
  have flag := call_time (e := z) (r := fun t => r (f t)) (L := fun t => L (f t))
    (x := fun t => x (f t)) (p := fun t => p (f t)) (B := fun t => B (f t))
    (hr.base hz) (ho.base hz) (hx.base hz) hq hv ((hp.list hb).base hz) h
  have high := hk f hz hu hv hq h
  have low := ordinary_time (e := z) (r := fun t => r (f t)) (L := fun t => L (f t))
    (x := fun t => x (f t)) (p := fun t => p (f t)) (B := fun t => B (f t))
    (hr.base hz) (ho.base hz) (hx.base hz) (hp.base hz) (hb.base hz) hu hv
  apply (flag.test.branch high low).congr
  intro t
  unfold pick
  dsimp only
  split <;> rfl

end ATSP.Runtime.Process.Journal
