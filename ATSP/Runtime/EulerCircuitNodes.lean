/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitPorts

/-! # Vertex numbering before and after each gate stage -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact

open Network Network.Stages

namespace Task
variable (z : Task)

abbrev base := Compile.baseIndex z.L z.full

def first (w : z.E) :=
  if w.2.val = 0 then (z.base w.1.1.1).val
  else z.v + (w.2.val - 1 + z.stages * (z.pIndex w.1).val)

def second (w : z.E) :=
  if w.2.val = z.stages then (z.base w.1.1.2).val
  else z.v + (w.2.val + z.stages * (z.pIndex w.1).val)

def start (w : z.E) :=
  z.incidence true (z.first w) (Placement.left z.net w) (z.net.line.wire w).1

def stop (w : z.E) :=
  z.incidence false (z.second w) (Placement.right z.net w) (z.net.line.wire w).2

theorem start_eq (w : z.E) :
    (z.start w).1 = (z.vIndex (z.C.edge (.inl w)).1).val := by
  change _ = (z.vIndex (port true (z.net.line.wire w).1)).val
  obtain ⟨a,j⟩ := w
  unfold start
  induction j using Fin.cases with
  | zero =>
    rw [Line.start]
    rfl
  | succ i =>
    rw [Line.after,Line.tap]
    unfold first
    simp only [Fin.val_succ,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false]
    cases z.net.line.action a i <;> rfl

theorem stop_eq (w : z.E) :
    (z.stop w).1 = (z.vIndex (z.C.edge (.inl w)).2).val := by
  change _ = (z.vIndex (port false (z.net.line.wire w).2)).val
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
  have ha := h.base (i := fun t => (w t).1.1.1) hw.fst.fst.fst
  have hb := h.packet (a := fun t => (w t).1) hw.fst
  have d := (hw.snd.equal (.const 0)).branch ha
    (h.v.plus ((hw.snd.subN (.const 1)).plus (h.stages.times hb)))
  exact incidence_time (a := fun t => ((z t).net.line.wire (w t)).1)
    (v := fun t => Placement.left (z t).net (w t)) h
    (first_time (w := w) h hw) (left_time (w := w) h hw) d true

theorem stop_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).stop (w t)) := by
  have ha := h.base (i := fun t => (w t).1.1.2) hw.fst.fst.snd
  have hb := h.packet (a := fun t => (w t).1) hw.fst
  have d := (hw.snd.equal h.stages).branch ha
    (h.v.plus (hw.snd.plus (h.stages.times hb)))
  exact incidence_time (a := fun t => ((z t).net.line.wire (w t)).2)
    (v := fun t => Placement.right (z t).net (w t)) h
    (second_time (w := w) h hw) (right_time (w := w) h hw) d false

end ATSP.Runtime.EulerCircuit
