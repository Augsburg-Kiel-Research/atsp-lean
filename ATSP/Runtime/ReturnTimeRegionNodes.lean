/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionPorts

/-! # Regional solver. Vertex numbering before and after each gate stage -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open Network Network.Stages

namespace Task
variable (z : Task)

def first (w : z.E) : PlaceID :=
  if w.2.val = 0 then (some (vertex z.n w.1.1.1),none)
  else (none,some (z.label w.1,w.2.val - 1))

def second (w : z.E) : PlaceID :=
  if w.2.val = z.stages then (some (vertex z.n w.1.1.2),none)
  else (none,some (z.label w.1,w.2.val))

def start (w : z.E) :=
  z.incidence true (z.first w) (Placement.left z.net w) (z.net.line.wire w).1

def stop (w : z.E) :=
  z.incidence false (z.second w) (Placement.right z.net w) (z.net.line.wire w).2

theorem start_eq (w : z.E) :
    (z.start w).1 = z.post (Network.port true (z.net.line.wire w).1) := by
  obtain ⟨a,j⟩ := w
  unfold start
  induction j using Fin.cases with
  | zero =>
    rw [Line.start]
    rfl
  | succ i =>
    rw [Line.after,Line.tap]
    unfold first
    simp only [Fin.val_succ,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,Nat.add_sub_cancel]
    cases z.net.line.action a i <;> rfl

theorem stop_eq (w : z.E) :
    (z.stop w).1 = z.post (Network.port false (z.net.line.wire w).2) := by
  obtain ⟨a,j⟩ := w
  unfold stop
  induction j using Fin.lastCases with
  | last =>
    rw [Line.stop]
    unfold second
    rw [ite_eq_left (show (Fin.last z.stages).val = z.stages from rfl)]
    rfl
  | cast i =>
    rw [Line.before,Line.tap]
    unfold second
    simp only [Fin.val_castSucc,ne_of_lt i.isLt,ite_false]
    cases z.net.line.action a i <;> rfl

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task} {w : ∀ t, (z t).E}

theorem start_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).start (w t)) := by
  have d : Runs e (fun t => (z t).first (w t)) :=
    (hw.snd.equal (.const 0)).branch ((some_time hw.fst.fst.fst).pair (.const none))
      ((Runs.const none).pair (some_time (hw.fst.pair (hw.snd.subN (.const 1)))))
  exact incidence_time (a := fun t => ((z t).net.line.wire (w t)).1)
    (v := fun t => Placement.left (z t).net (w t)) h
    (first_time (w := w) h hw) (left_time (w := w) h hw) d true

theorem stop_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).stop (w t)) := by
  have d : Runs e (fun t => (z t).second (w t)) :=
    (hw.snd.equal h.stages).branch ((some_time hw.fst.fst.snd).pair (.const none))
      ((Runs.const none).pair (some_time hw))
  exact incidence_time (a := fun t => ((z t).net.line.wire (w t)).2)
    (v := fun t => Placement.right (z t).net (w t)) h
    (second_time (w := w) h hw) (right_time (w := w) h hw) d false

end Region
end ATSP.Runtime.ReturnTime
