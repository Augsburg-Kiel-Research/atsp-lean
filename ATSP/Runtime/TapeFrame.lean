/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxRunner
public import ATSP.Runtime.TapeScale

/-! # Constructing the homogeneous feasibility query on tapes

The input gives the number of columns in unary and the box radius in binary.
Box equations precede the original inequalities. Each original row receives
a separate slack variable. The explicit width also covers an empty matrix.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1500000
@[expose] public section
namespace ATSP.Runtime.Tape

open Turing.MultiTapeTM ComputableInPolyTime WTAP.Frontier

def unitRow (n i : ℕ) : List ℤ :=
  (List.range n).map fun j => if j = i then 1 else 0

def boxRows (z : (ℕ × ℕ) × Integer) :=
  (List.range z.1.1).map fun i =>
    (-(z.1.2 : ℤ)) :: (unitRow z.1.1 i ++
      (unitRow z.1.1 i ++ List.replicate z.2.2.length 0))

def slackRows (z : Integer) :=
  (List.range z.2.length).map fun i =>
    let r := z.1.getD i []
    (-z.2.getD i 0) :: (r ++ (r.map Neg.neg ++ unitRow z.2.length i))

def frame (z : (ℕ × ℕ) × Integer) : Hom.Data :=
  (1 + (z.1.1 + (z.1.1 + z.2.2.length)), boxRows z ++ slackRows z.2)

theorem unitRow_time :
    ComputableInPolyTime (fun z : ℕ × ℕ => unitRow z.1 z.2)
      (encProd encUnary encUnary) (encList encIntBin) := by
  polytime [unitRow]

theorem boxRows_time :
    ComputableInPolyTime boxRows (encProd (encProd encUnary encNat) integerEnc)
      (encList (encList encIntBin)) := by
  unfold integerEnc
  polytime [boxRows,unitRow]

theorem slackRows_time :
    ComputableInPolyTime slackRows integerEnc (encList (encList encIntBin)) := by
  unfold integerEnc
  polytime [slackRows,unitRow]

theorem frame_time :
    ComputableInPolyTime frame (encProd (encProd encUnary encNat) integerEnc) Hom.dataEnc := by
  have z := id' (encIn := encProd (encProd encUnary encNat) integerEnc)
  unfold integerEnc at z
  have m := (length_list encIntBin).comp z.snd'.snd'
  have n := z.fst'.fst'
  exact (unary_add' (const 1) (unary_add' n (unary_add' n m))).prod
    ((listAppend (encList encIntBin)).comp (boxRows_time.prod (slackRows_time.comp z.snd')))

variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem unitRow_eq (l : List I) (h : l.Nodup) {i : ℕ} (hi : i < l.length) :
    unitRow l.length i = l.map fun j => if j = l[i] then 1 else 0 := by
  apply List.ext_getElem (by simp [unitRow])
  intro j _ hj
  have hj' : j < l.length := by simpa using hj
  have eq : l[j] = l[i] ↔ j = i := h.getElem_inj_iff
  simp only [unitRow,List.getElem_map,List.getElem_range,eq]

open BoxLP in
theorem frame_eq (r : Order I) (s : Order J) (M : I → J → ℤ) (b : I → ℤ) (B : ℕ) :
    frame ((s.items.length,B),(r.items.map (fun i => s.items.map (M i)),r.items.map b)) =
      Hom.encode (columns r s).items (rows r s).items (BoxLP.frame M b B) := by
  simp only [frame,Hom.encode,columns,rows,Order.sum,unitOrder,List.length_append,
    List.length_map,List.length_cons,List.map_append,List.map_map,
    Function.comp_def,List.map_cons,List.map_nil,List.nil_append,List.cons_append,
    BoxLP.frame,List.map_const',Prod.mk.injEq]
  refine ⟨Nat.add_comm _ _, ?_⟩
  apply congrArg₂ (· ++ ·)
  · apply List.ext_getElem (by simp [boxRows])
    intro j _ hj
    have hj' : j < s.items.length := by simpa using hj
    simp only [boxRows,List.getElem_map,List.getElem_range,List.length_map,
      unitRow_eq s.items s.nodup hj']
  · apply List.ext_getElem (by simp [slackRows])
    intro i _ hi
    have hi' : i < r.items.length := by simpa using hi
    have hi₀ : i < (r.items.map b).length := by simpa using hi'
    have hi₁ : i < (r.items.map (fun k => s.items.map (M k))).length := by simpa using hi'
    simp only [slackRows,List.getElem_map,List.getElem_range,List.length_map,
      unitRow_eq r.items r.nodup hi',List.getD_eq_getElem _ _ hi₀,List.getD_eq_getElem _ _ hi₁,
      List.map_map,Function.comp_def]

end ATSP.Runtime.Tape
