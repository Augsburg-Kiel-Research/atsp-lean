/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTime
public import ATSP.Runtime.TollTime

/-! # The gate capacities from the primal and split tables -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ u, Amount (Fin (n u))} {D : ∀ u, Finset (Fin (n u))}
    {q : ∀ u, Port (Fin (n u))}

theorem flow_side_time (hx : HasGraph e x) (hq : Runs e (fun u => pid (q u))) :
    Runs e (fun u => x u (if (q u).1 then (q u).2.2 else (q u).2.2.swap)) := by
  have i := hq.snd.snd.fst
  have j := hq.snd.snd.snd
  apply (hq.fst.test.branch (val_time hx.fst hx.snd i j) (val_time hx.fst hx.snd j i)).congr
  intro u
  simp only [pid,val_vector]
  split <;> rfl

theorem capacity_time (hx : HasGraph e x) (hφ : HasGraph e φ)
    (hd : HasVertices e D) (hq : Runs e (fun u => pid (q u))) :
    Runs e (fun u => capacity (x u) (φ u) (D u) (q u)) := by
  have a := flow_side_time hx hq
  have b := flow_side_time hφ hq
  have t := enters_time hd hq.snd.snd.fst hq.snd.snd.snd
  apply ((hq.snd.fst.test.branch b (a.sub b)).mul t).congr
  intro u
  simp only [pid,enter_eq,capacity]
  rfl

theorem caps_time (hx : HasGraph e x) (hφ : HasGraph e φ) (hd : HasVertices e D) :
    Runs e (fun u => table pid (capacity (x u) (φ u) (D u))) := by
  let l := fun u => items (Port (Fin (n u)))
  have ht := Runs.item l e (fun _ => pid)
  refine Scan.map (ports (n := n) hx.fst) _ (ht.pair ?_)
  exact capacity_time (Ω := Cursor l) (x := fun u => x u.w) (φ := fun u => φ u.w)
    (D := fun u => D u.w) (q := fun u => u.item) hx.capture hφ.capture hd.capture ht

theorem zero_time (hn : Runs e n) : HasGraph e (n := n) (fun _ => 0) :=
  hn.pair (Scan.map (product (verts hn) (verts hn)) (fun _ _ => (0:ℚ)) (.const 0))

end ATSP.Runtime.GateTape
