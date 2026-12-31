/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionTape
public import ATSP.Machine.RuntimePairs

/-! # The binary representation of graphs with one additional vertex -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP

open Finset

theorem order_eq (n : ℕ) : order n = (List.finRange (n+1)).map (equiv n).symm := by
  rw [List.finRange_succ]
  simp [order,Order.option,finOrder,equiv,List.map_map,Function.comp_def]

theorem range_eq (n : ℕ) : List.range (n+1) = (order n).map (vertex n) := by
  rw [order_eq,List.map_map]
  apply List.ext_getElem (by simp)
  intro k hk hk'
  simp only [List.getElem_map,List.getElem_range,Function.comp_apply,← equiv_val,
    Equiv.apply_symm_apply,List.getElem_finRange]
  rfl

def numbered {n : ℕ} (a : Amount (V n)) : Amount (Fin (n+1)) :=
  fun p => a ((equiv n).symm p.1,(equiv n).symm p.2)

theorem vector_eq {n : ℕ} (a : Amount (V n)) : vector a = Flat.vector (numbered a) := by
  change _ = ((List.finRange (n+1)).product (List.finRange (n+1))).map (numbered a)
  simp only [vector,order_eq,List.product,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def,numbered]

theorem val_vector {n : ℕ} (a : Amount (V n)) (i j : V n) :
    Pricing.val (n+1) (vector a) (vertex n i) (vertex n j) = a (i,j) := by
  rw [vector_eq,← equiv_val,← equiv_val,Pricing.val_vector]
  simp only [numbered,Equiv.symm_apply_apply]

abbrev arcOrder (n : ℕ) := (inferInstance : Order (V n × V n))

theorem vector_list {n : ℕ} (a : Amount (V n)) :
    vector a = (arcOrder n).items.map a := by
  change _ = ((order n).product (order n)).map a
  simp only [vector,List.product,List.map_flatMap,List.map_map,Function.comp_def]

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {a b : ∀ t, Amount (V (n t))} {i j : ∀ t, V (n t)}

theorem order_time (hn : Runs e n) : HasOrder e (fun t => order (n t)) :=
  ((hn.plus (.const 1)).range).congr fun t => range_eq (n t)

theorem vertices (hn : Runs e n) : HasVertices e (fun t => (univ : Finset (V (n t)))) := by
  apply ((order_time hn).toSet (a := fun t => vertex (n t))).congr
  intro t
  exact congrArg (pack (vertex (n t))) (eq_univ_of_forall (fun i =>
    List.mem_toFinset.mpr ((finOrder (n t)).option.full i)))

theorem flow_time (ha : HasGraph e a) (hu : Runs e (fun t => vertex (n t) (i t)))
    (hv : Runs e (fun t => vertex (n t) (j t))) :
    Runs e (fun t => a t (i t,j t)) :=
  (Pricing.val_time (ha.fst.plus (.const 1)) ha.snd hu hv).congr fun _ => val_vector _ _ _

theorem transpose_time (ha : HasGraph e a) : HasGraph e (fun t => Rank.rev (a t)) := by
  let L := fun t => (order (n t)).product (order (n t))
  let k := fun t (p : V (n t) × V (n t)) => (vertex (n t) p.1,vertex (n t) p.2)
  have h := Runs.item L e k
  have z := flow_time (e := read L e k) (a := fun u => a u.w)
    (i := fun u => u.item.2) (j := fun u => u.item.1) ha.capture h.snd h.fst
  have g := order_time (n := n) ha.fst
  exact ha.fst.pair (((g.product g).map (fun t => Rank.rev (a t)) z).congr
    fun t => (vector_list _).symm)

theorem difference_time (ha : HasGraph e a) (hb : HasGraph e b) :
    HasGraph e (fun t => a t - b t) := by
  let L := fun t => (order (n t)).product (order (n t))
  let k := fun t (p : V (n t) × V (n t)) => (vertex (n t) p.1,vertex (n t) p.2)
  have h := Runs.item L e k
  have z (x : ∀ t, Amount (V (n t))) (hx : HasGraph e x) :=
    flow_time (e := read L e k) (a := fun u => x u.w)
      (i := fun u => u.item.1) (j := fun u => u.item.2) hx.capture h.fst h.snd
  have g := order_time (n := n) ha.fst
  exact ha.fst.pair (((g.product g).map (fun t => a t - b t) ((z a ha).sub (z b hb))).congr
    fun t => (vector_list _).symm)

end ATSP.Runtime.OptionTape
