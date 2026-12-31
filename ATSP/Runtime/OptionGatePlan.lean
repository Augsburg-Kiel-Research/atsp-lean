/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateCapacity
public import ATSP.Runtime.GateCases

/-! # Subdivided graphs. Reading reservations at the stopped descendants of an active plan -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine Local OfferLP BoxLP Gate

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ u, Amount (V (n u))} {cap : ∀ u, Port (V (n u)) → ℚ}
    {τ : Ω → ℚ} {q : ∀ u, Port (V (n u))} {p : ∀ u, Plan (cap u) (τ u)}
    {j : ∀ u, Col (V (n u))}

theorem vector_time (hn : Runs e n) (hp : Runs e (fun x => plan (p x)))
    (hj : Runs e (fun x => col (j x))) :
    Runs e (fun x => vector (p x) (j x)) := by
  have ht : Runs e (fun x => table col (vector (p x))) := by
    apply (Runs.zip (columns hn) hp).congr
    intro x
    unfold plan GateTape.table
    dsimp only
    generalize items (Col (V (n x))) = l
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  exact lookup (fun _ => col_inj) ht hj

theorem selected_time (hn : Runs e n) (hp : Runs e (fun x => plan (p x)))
    (hq : Runs e (fun x => pid (q x))) :
    Runs e (fun x => (p x).selected (q x)) := by
  let l := fun x => items (G (V (n x)))
  have g := Runs.item l e (fun _ => gid)
  have he := vector_time (Ω := Cursor l) (p := fun u => p u.w)
    (j := fun u => (true,q u.w,u.item)) hn.capture hp.capture
      ((Runs.const true).pair (hq.capture.pair g))
  apply (Runs.sum ((gates hn).map (fun x => (p x).arrive (q x)) he)).congr
  intro x
  let o : Order (G (V (n x))) := inferInstance
  have eq : o.items.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
    List.mem_toFinset.mpr (o.full _)
  exact (List.sum_toFinset ((p x).arrive (q x)) o.nodup).symm.trans
    (congrArg (fun s => ∑ i ∈ s, (p x).arrive (q x) i) eq)

def ceiling {m : ℕ} (a : Amount (V m)) (D : Finset (V m))
    {c : Port (V m) → ℚ} {r : ℚ} (t : Plan c r) (b : Bool) (v : Port (V m)) :=
  if v.1 = b ∧ v.2.1 = false then
    a (if b then v.2.2 else v.2.2.swap) - t.selected (b,true,v.2.2)
  else capacity a 0 D v

variable {D : ∀ u, Finset (V (n u))} {b : Ω → Bool}

theorem ceiling_time (hx : HasGraph e x) (hd : HasVertices e D)
    (hp : Runs e (fun x => plan (p x))) (hb : Runs e b) (hq : Runs e (fun x => pid (q x))) :
    Runs e (fun u => ceiling (x u) (D u) (p u) (b u) (q u)) := by
  let v := fun u => (b u,true,(q u).2.2)
  have hv : Runs e (fun u => pid (v u)) := hb.pair ((Runs.const true).pair hq.snd.snd)
  exact ((hq.fst.equal hb).conj (hq.snd.fst.equal (.const false))).branch
    ((flow_side_time hx hv).sub (selected_time hx.fst hp hv))
    (capacity_time hx (zero_time hx.fst) hd hq)

theorem ceilings_time (hx : HasGraph e x) (hd : HasVertices e D)
    (hp : Runs e (fun x => plan (p x))) (hb : Runs e b) :
    Runs e (fun u => table pid (ceiling (x u) (D u) (p u) (b u))) := by
  let l := fun u => items (Port (V (n u)))
  have ht := Runs.item l e (fun _ => pid)
  refine Scan.map (ports (n := n) hx.fst) _ (ht.pair ?_)
  exact ceiling_time (Ω := Cursor l) (x := fun u => x u.w) (p := fun u => p u.w)
    (D := fun u => D u.w) (q := fun u => u.item) hx.capture hd.capture hp.capture hb.capture ht

end ATSP.Runtime.OptionGate
