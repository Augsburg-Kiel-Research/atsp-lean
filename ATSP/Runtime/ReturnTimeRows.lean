/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Match
public import ATSP.Runtime.AssignmentTimeFlow
public import ATSP.Runtime.GateTimeLists
import Mathlib.Tactic.NormNum

/-! # Assignment rows on arbitrary encoded labels, with diagonal arcs

Both sides of the matching use the same label order. An arc is
addressed by two positions. Labels can themselves contain sets.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine Assignment BoxLP

variable {A U : Type} [DecidableEq U] [Fintype U]
    [Inhabited A] [BEq A] [LawfulBEq A]

abbrev Matrix (A : Type) := List ((A × A) × ℚ)

def row (L : List A) (d : Matrix A) (v : ℕ) : FlowTape.Arc :=
  let k := L.length
  if v < k then (k + v,v,1,0,0)
  else
    let i := (v-k) / k
    let j := (v-k) % k
    let a := L[i]?.getD default
    let b := L[j]?.getD default
    (i,k+j,0,1,(d.lookup (a,b)).getD 0)

def request (L : List A) (d : Matrix A) : FlowTape.Input :=
  (L.length + L.length,
    (List.range (L.length + L.length * L.length)).map (row L d))

def costs (o : Order U) (a : U → A) (d : U → U → ℚ) : Matrix A :=
  letI : Order U := o
  GateTape.table (Prod.map a a) (fun p => d p.1 p.2)

variable (o : Order U) (a : U → A) (d : U → U → ℚ)

omit [Fintype U] [BEq A] [LawfulBEq A] in
theorem position (i : U) : (o.items.map a)[o.rank i]?.getD default = a i := by
  rw [List.getElem?_map,List.getElem?_eq_getElem
    (show o.rank i < o.items.length from (o.numbering i).isLt)]
  exact congrArg a (o.numbering.symm_apply_apply i)

omit [Fintype U] [DecidableEq U] [Inhabited A] in
theorem costs_lookup (ha : Function.Injective a) (i j : U) :
    (costs o a d).lookup (a i,a j) = some (d i j) :=
  letI : Order U := o
  GateTape.read_table (Prod.map a a) (ha.prodMap ha) (fun p => d p.1 p.2) (i,j)

theorem row_eq (ha : Function.Injective a) (v : U ⊕ U × U) :
    row (o.items.map a) (costs o a d) (arcIndex o v).val =
      FlowTape.row (Match.circuit d) (nodeIndex o) v := by
  cases v with
  | inl i =>
    change row _ _ (o.rank i) =
      (o.items.length + o.rank i,o.rank i,((1:ℤ):ℚ),((1-1:ℤ).toNat:ℚ),0)
    simp only [row,List.length_map,ite_eq_left (show o.rank i < o.items.length
      from (o.numbering i).isLt)]
    norm_num
  | inr p =>
    rcases p with ⟨i,j⟩
    have hj : o.rank j < o.items.length := (o.numbering j).isLt
    have hp : 0 < o.items.length := Nat.zero_lt_of_lt hj
    have index : (arcIndex o (.inr (i,j))).val =
        o.items.length + (o.rank j + o.items.length * o.rank i) := rfl
    simp only [row,List.length_map,index,not_lt.mpr (Nat.le_add_right _ _),
      ite_false,Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hj,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,position,
      costs_lookup o a d ha,Option.getD_some]
    change (_,_,_,_,_) = (o.rank i,o.items.length + o.rank j,((0:ℤ):ℚ),
      ((1-0:ℤ).toNat:ℚ),d i j)
    norm_num

theorem request_eq (ha : Function.Injective a) :
    request (o.items.map a) (costs o a d) =
      FlowTape.data (Match.circuit d) (nodeIndex o) (arcIndex o) := by
  simp only [request,List.length_map,FlowTape.data]
  rw [← FlowTape.index_map]
  apply congrArg (Prod.mk _)
  apply List.map_congr_left
  intro i _
  obtain ⟨v,rfl⟩ := (arcIndex o).surjective i
  rw [Equiv.symm_apply_apply,row_eq o a d ha]

omit [Inhabited A] [Fintype U] in
theorem rank_eq (ha : Function.Injective a) (i : U) :
    (o.items.map a).idxOf (a i) = o.rank i := by
  let k : Fin (o.items.map a).length := ⟨o.rank i,by
    rw [List.length_map]; exact (o.numbering i).isLt⟩
  have he : (o.items.map a).get k = a i := by
    rw [List.get_eq_getElem,List.getElem_map]
    exact congrArg a (o.numbering.symm_apply_apply i)
  rw [← he,List.get_idxOf (o.nodup.map ha)]

end ATSP.Runtime.ReturnTime
