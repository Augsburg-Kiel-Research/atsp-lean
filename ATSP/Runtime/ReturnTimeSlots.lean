/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimePenalty
public import ATSP.Runtime.ReturnTimeMatch

/-! # The uniform assignment oracle for the two-path packing -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices.Compact

variable {m : ℕ}

@[instance_reducible] def slots (s t : Fin m) (p : Point (Fin m)) :=
  Twins.augmented (labels s t p)

def permutation (x : Amount (Fin m)) (s t : Fin m) (p : Point (Fin m)) :=
  Match.solve (slots s t p).items (slots s t p).full (charge x s t p)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {p : ∀ u, Point (Fin (n u))}
    {x : ∀ u, Amount (Fin (n u))} {i j : ∀ u, Nodes (s u) (t u) (p u)}

theorem charge_time (hx : Reach.HasGraph e x) (hL : Runs e (fun u => tags (s u) (t u) (p u)))
    (ha : Runs e (fun u => key (PathPack.tag (s u) (t u) (p u) (s u) true)))
    (hb : Runs e (fun u => key (PathPack.tag (s u) (t u) (p u) (t u) true)))
    (hi : Runs e (fun u => slot (i u))) (hj : Runs e (fun u => slot (j u))) :
    Runs e (fun u => charge (x u) (s u) (t u) (p u) (i u) (j u)) :=
  (penalty_time hx.fst hx.snd hL ha hb hi hj).congr fun _ => penalty_eq _ _ _ _ _ _

theorem costs_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val)) :
    Runs e (fun u => costs (slots (s u) (t u) (p u)) slot (charge (x u) (s u) (t u) (p u))) := by
  let U := fun u => Nodes (s u) (t u) (p u)
  let _ : ∀ u, Order (U u) := fun u => slots (s u) (t u) (p u)
  let pairs := fun u => GateTape.items (U u × U u)
  let f := fun u (q : U u × U u) => (slot q.1,slot q.2)
  have hL := tags_time hp hs ht
  have h : GateTape.Catalog e (I := U) (fun _ => slot) := augmented_time hL
  have hP : Scan e pairs f := GateTape.product h h
  have hq := Runs.item pairs e f
  have ha := tag_time hp hs ht hs (.const true)
  have hb := tag_time hp hs ht ht (.const true)
  refine hP.map (fun u q => (f u q,charge (x u) (s u) (t u) (p u) q.1 q.2)) (hq.pair ?_)
  exact charge_time (e := read pairs e f) (x := fun u => x u.w) (p := fun u => p u.w)
    (s := fun u => s u.w) (t := fun u => t u.w)
    (i := fun u => u.item.1) (j := fun u => u.item.2)
    hx.capture hL.capture ha.capture hb.capture hq.fst hq.snd

theorem permutation_time (hx : Reach.HasGraph e x) (hp : HasHeights e p)
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hi : Runs e (fun u => slot (i u))) :
    Runs e (fun u => slot (permutation (x u) (s u) (t u) (p u) (i u))) :=
  solve_time (o := fun u => slots (s u) (t u) (p u)) (a := fun _ => slot) (i := i)
    (d := fun u => charge (x u) (s u) (t u) (p u)) (fun _ => slot_inj _)
    (augmented_time (tags_time hp hs ht)) (costs_time hx hp hs ht) hi

end ATSP.Runtime.ReturnTime
