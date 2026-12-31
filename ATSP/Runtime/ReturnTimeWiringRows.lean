/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWiringModel

/-! # Exact lower bounds and residual capacities in the spliced graph -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Wiring

open EulerStack

def row {A B : Type} [DecidableEq A] (n : ℕ) (l : List A) (a : ArcRecord A B) : FlowTape.Arc :=
  let low : ℚ := if a.2.2.2.1 then 1 else 0
  let high := EulerStack.copies (EulerStack.limit n) a.2.2.2.2.1
  (l.idxOf a.2.1,l.idxOf a.2.2.1,low,(high : ℚ) - low,a.2.2.2.2.2)

namespace Scene
variable {A B : Type} (z : Scene A B)

theorem record_inj : Function.Injective z.record :=
  fun _ _ h => z.label_inj (congrArg Prod.fst h)

theorem low (i : z.J) : z.C.low i = if z.fixed i then 1 else 0 := by cases i <;> rfl
theorem high (i : z.J) : z.C.high i = ⌈z.C.mass i⌉ := by cases i <;> rfl

theorem upper (i : z.J) : (z.C.high i : ℚ) ≤ (EulerStack.limit z.q.n : ℚ) := by
  have h : z.C.high i ≤ ((EulerStack.limit z.q.n : ℕ) : ℤ) := by
    rw [z.high,Int.ceil_le,Int.cast_natCast]
    exact z.bounded i
  exact (Int.cast_le.mpr h).trans_eq (Int.cast_natCast _)

theorem index_map {I : Type} [DecidableEq I] {l : List I} (h : ∀ i, i ∈ l) :
    (List.finRange l.dedup.length).map (Return.numbered h).symm = l.dedup := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map,List.getElem_finRange]
  rfl

attribute [local instance 5000] instBEqOfDecidableEq
variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem vertex_index (i : z.V) :
    (z.vertices.dedup.map z.vert).idxOf (z.vert i) = (z.idxV i).val :=
  mapped_index z.vertices.dedup i z.vert z.vert_inj

omit [DecidableEq A] in
theorem label_index (i : z.J) :
    (z.labels.dedup.map z.label).idxOf (z.label i) = (z.idxJ i).val :=
  mapped_index z.labels.dedup i z.label z.label_inj

omit [DecidableEq B] in
theorem row_eq (i : z.J) :
    row z.q.n (z.vertices.dedup.map z.vert) (z.record i) = FlowTape.row z.C z.idxV i := by
  have lo : (if z.fixed i then (1:ℚ) else 0) = (z.C.low i : ℚ) := by
    rw [z.low,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
  have h := (z.C.range i).1.trans (z.C.range i).2
  have hh : z.C.low i ≤ z.C.high i := Int.cast_le.mp h
  have hu := (z.C.low_nn i).trans hh
  have he : (((z.C.high i - z.C.low i).toNat : ℕ) : ℚ) =
      (z.C.high i : ℚ) - (z.C.low i : ℚ) := by
    rw [← Int.cast_sub,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hh)]
  have he' : ((z.C.high i).toNat : ℚ) = (z.C.high i : ℚ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hu]
  simp only [row,record,FlowTape.row,Flow.capacity,z.vertex_index,ceil_eq (z.bounded i),← z.high,
    he,he']
  rw [← lo]
  rfl

omit [DecidableEq B] in
theorem data_eq :
    ((z.vertices.dedup.map z.vert).length,
      (z.labels.dedup.map z.record).map (row z.q.n (z.vertices.dedup.map z.vert))) = z.d := by
  rw [List.length_map,d,FlowTape.data,List.map_map]
  apply congrArg (Prod.mk _)
  have g := congrArg (List.map (FlowTape.row z.C z.idxV)) (index_map z.fullJ)
  rw [List.map_map] at g
  apply Eq.trans _ g.symm
  exact List.map_congr_left (fun i _ => z.row_eq _)
end Scene

end Wiring

end ATSP.Runtime.ReturnTime
