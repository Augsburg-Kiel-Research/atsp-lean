/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateSolver
public import ATSP.Runtime.TollTime

/-! # Subdivided graphs. The gate capacities from the primal and split tables -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local

theorem enter_eq {n : ℕ} (S : Finset (V n)) (i j : V n) :
    Pricing.entersList (pack (vertex n) S) (vertex n i) (vertex n j) = Prices.enters S (i,j) := by
  simp [Pricing.entersList,Prices.enters]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ u, Amount (V (n u))} {D : ∀ u, Finset (V (n u))}
    {q : ∀ u, Port (V (n u))}

theorem flow_side_time (hx : HasGraph e x) (hq : Runs e (fun u => pid (q u))) :
    Runs e (fun u => x u (if (q u).1 then (q u).2.2 else (q u).2.2.swap)) := by
  have i := hq.snd.snd.fst
  have j := hq.snd.snd.snd
  apply (hq.fst.test.branch (Pricing.val_time (hx.fst.plus (.const 1)) hx.snd i j) (Pricing.val_time (hx.fst.plus (.const 1)) hx.snd j i)).congr
  intro u
  simp only [pid,val_vector]
  split <;> rfl

theorem capacity_time (hx : HasGraph e x) (hφ : HasGraph e φ)
    (hd : HasVertices e D) (hq : Runs e (fun u => pid (q u))) :
    Runs e (fun u => capacity (x u) (φ u) (D u) (q u)) := by
  have a := flow_side_time hx hq
  have b := flow_side_time hφ hq
  have t := Pricing.enters_time hd hq.snd.snd.fst hq.snd.snd.snd
  apply ((hq.snd.fst.test.branch b (a.sub b)).mul t).congr
  intro u
  simp only [pid,enter_eq,capacity]
  rfl

theorem caps_time (hx : HasGraph e x) (hφ : HasGraph e φ) (hd : HasVertices e D) :
    Runs e (fun u => table pid (capacity (x u) (φ u) (D u))) := by
  let l := fun u => items (Port (V (n u)))
  have ht := Runs.item l e (fun _ => pid)
  refine Scan.map (ports (n := n) hx.fst) _ (ht.pair ?_)
  exact capacity_time (Ω := Cursor l) (x := fun u => x u.w) (φ := fun u => φ u.w)
    (D := fun u => D u.w) (q := fun u => u.item) hx.capture hφ.capture hd.capture ht

theorem zero_time (hn : Runs e n) : HasGraph e (n := n) (fun _ => 0) :=
  hn.pair ((Scan.map (product (verts hn) (verts hn)) (fun _ _ => (0:ℚ)) (.const 0)).congr
    (fun _ => (OptionTape.vector_list _).symm))

end ATSP.Runtime.OptionGate
