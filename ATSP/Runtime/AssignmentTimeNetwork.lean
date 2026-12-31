/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeFlow
public import ATSP.Runtime.AssignmentTour
public import ATSP.Runtime.DPSubset

/-! # The bipartite assignment network in row-major order

The first block gives the unit return arcs. The second block
contains every ordered pair of active vertices, including diagonal
pairs with zero capacity. Each entry uses the original metric. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Halving
open ATSP.Machine Assignment

def entry (m : ℕ) (d : List ℚ) (L : List ℕ) (v : ℕ) : FlowTape.Arc :=
  let k := L.length
  if v < k then (k + v,v,1,0,0)
  else
    let i := (v-k) / k
    let j := (v-k) % k
    let s := L[i]?.getD 0
    let t := L[j]?.getD 0
    (i,k+j,0,if i = j then 0 else 1,d[s*m+t]?.getD 0)

def request (m : ℕ) (d : List ℚ) (L : List ℕ) : FlowTape.Input :=
  (L.length + L.length,
    (List.range (L.length + L.length * L.length)).map (entry m d L))

variable {m : ℕ} {A : Finset (Fin m)} (c : DirectedMetric (Fin m))
    (o : BoxLP.Order A) (h : 2 ≤ A.card)

def tag (i : A) := i.val.val

def task := circuit (fun i j : A => c.cost i j) (by rwa [Fintype.card_coe] : 2 ≤ Fintype.card A)

theorem position (i : A) :
    (o.items.map tag)[o.rank i]?.getD 0 = tag i := by
  rw [List.getElem?_map,List.getElem?_eq_getElem (show o.rank i < o.items.length from (o.numbering i).isLt)]
  exact congrArg tag (o.numbering.symm_apply_apply i)

theorem inr_number (i j : A) :
    (arcIndex o (.inr (i,j))).val = o.items.length + (o.rank j + o.items.length * o.rank i) :=
  rfl

theorem entry_eq (v : (A : Type) ⊕ A × A) :
    entry m (MetricTape.entries c) (o.items.map tag) (arcIndex o v).val =
      FlowTape.row (task c h) (nodeIndex o) v := by
  cases v with
  | inl i =>
    change entry _ _ _ (o.rank i) = (o.items.length + o.rank i,o.rank i,((1:ℤ):ℚ),((1-1:ℤ).toNat:ℚ),0)
    simp only [entry,List.length_map,ite_eq_left (show o.rank i < o.items.length
      from (o.numbering i).isLt)]
    norm_num
  | inr p =>
    rcases p with ⟨i,j⟩
    have hj : o.rank j < o.items.length := (o.numbering j).isLt
    have hp : 0 < o.items.length := Nat.zero_lt_of_lt hj
    have hi : o.rank i = o.rank j ↔ i = j := o.rank_injective.eq_iff
    simp only [entry,List.length_map,inr_number,not_lt.mpr (Nat.le_add_right _ _),
      ite_false,Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hj,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,position,hi]
    rw [show (MetricTape.entries c)[tag i*m + tag j]? = some (c.cost i j) from
      MetricTape.read c i j]
    change (_,_,_,_,_) = (o.rank i,o.items.length + o.rank j,((0:ℤ):ℚ),
      (((if i = j then 0 else 1 : ℤ) - 0).toNat:ℚ),c.cost i j)
    by_cases he : i = j <;> simp [he]

theorem request_eq :
    request m (MetricTape.entries c) (o.items.map tag) =
      FlowTape.data (task c h) (nodeIndex o) (arcIndex o) := by
  simp only [request,List.length_map,FlowTape.data]
  rw [← FlowTape.index_map]
  apply congrArg (Prod.mk _)
  apply List.map_congr_left
  intro i _
  obtain ⟨v,rfl⟩ := (arcIndex o).surjective i
  rw [Equiv.symm_apply_apply,entry_eq]

end ATSP.Runtime.Halving
