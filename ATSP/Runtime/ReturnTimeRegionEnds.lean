/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionAction

/-! # Regional solver. The gate names and physical vertices at both ends of a wire -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open Network.Stages EulerStack

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task} {w : ∀ t, (z t).E}

theorem first_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => atGate key ((z t).net.line.wire (w t)).1) := by
  refine Runs.split (hw.snd.equal (.const 0)) ?_ ?_
  · apply (Runs.const none).congr
    intro t
    have eq : (w t.val).2 = 0 := Fin.ext t.property
    change none = atGate key ((z t.val).net.line.wire ((w t.val).1,(w t.val).2)).1
    rw [eq,Line.start]
    rfl
  · let U := {t // (w t).2.val ≠ 0}
    let j := fun t : U => (⟨(w t).2.val - 1,by
      have hh := (w t).2.isLt
      have := t.property
      change (w t).2.val < (z t).stages + 1 at hh
      omega⟩ : Fin (z t).stages)
    apply (tap_time (Ω := U) (z := fun t => z t) (j := j) (a := fun t => (w t).1)
      (h.reindex Subtype.val) (hw.fst.reindex Subtype.val)
      ((hw.snd.reindex Subtype.val).subN (.const 1)) true).congr
    intro t
    have eq : (w t.val).2 = (j t).succ := by
      apply Fin.ext
      change (w t.val).2.val = (w t.val).2.val - 1 + 1
      exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr t.property)).symm
    change _ = atGate key ((z t.val).net.line.wire ((w t.val).1,(w t.val).2)).1
    rw [eq,Line.after]

theorem second_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => atGate key ((z t).net.line.wire (w t)).2) := by
  refine Runs.split (hw.snd.ltN h.stages) ?_ ?_
  · let U := {t // (w t).2.val < (z t).stages}
    let j := fun t : U => (⟨(w t).2.val,t.property⟩ : Fin (z t).stages)
    apply (tap_time (Ω := U) (z := fun t => z t) (j := j) (a := fun t => (w t).1)
      (h.reindex Subtype.val) (hw.fst.reindex Subtype.val) (hw.snd.reindex Subtype.val) false).congr
    intro t
    exact congrArg (atGate key) ((z t.val).net.line.before (w t.val).1 (j t)).symm
  · apply (Runs.const none).congr
    intro t
    have eq : (w t.val).2 = Fin.last (z t.val).stages :=
      Fin.ext (le_antisymm (Nat.le_of_lt_succ (w t.val).2.isLt) (le_of_not_gt t.property))
    change none = atGate key ((z t.val).net.line.wire ((w t.val).1,(w t.val).2)).2
    rw [eq,Line.stop]
    rfl

theorem left_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => vertex (z t).n (Placement.left (z t).net (w t))) := by
  apply ((hw.snd.leN h.count).branch hw.fst.fst.fst hw.fst.fst.snd).congr
  intro t
  unfold Placement.left
  rw [apply_ite (vertex _)]
  rfl

theorem right_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => vertex (z t).n (Placement.right (z t).net (w t))) := by
  apply ((hw.snd.ltN h.count).branch hw.fst.fst.fst hw.fst.fst.snd).congr
  intro t
  unfold Placement.right
  rw [apply_ite (vertex _)]
  rfl

end Region
end ATSP.Runtime.ReturnTime
