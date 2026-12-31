/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionSplit
public import ATSP.Runtime.ReturnTimeRegionNodes

/-! # Exact incidence, capacity and billing on both sides of each clipped wire -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

namespace Task
variable (z : Task)
abbrev raw := (Return.clipped z.B).raw

theorem ends_eq (w : z.E) :
    ((some (z.start w).1,none) : HubID) =
      z.hub (Clip.ends (A := z.B.routing) w false) ∧
    ((some (z.stop w).1,none) : HubID) =
      z.hub (Clip.ends (A := z.B.routing) w true) := by
  rw [z.start_eq,z.stop_eq]
  exact ⟨rfl,rfl⟩
end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
variable {w : ∀ t, (z t).E} {i : ∀ t, (z t).J}

theorem entry_time (h : Readable e z)
    (hi : Runs e (fun t => (z t).joint (i t)))
    (ha : Runs e (fun t => (z t).hub ((z t).raw (i t)).1))
    (hb : Runs e (fun t => (z t).hub ((z t).raw (i t)).2))
    (hf : Runs e (fun t => (z t).graph.fixed (i t)))
    (hm : Runs e (fun t => (z t).graph.mass (i t)))
    (hc : Runs e (fun t => (z t).graph.cost (i t))) :
    Runs e (fun t => (z t).entry (i t)) := by
  have a := h.orient.test.branch hb ha
  have b := h.orient.test.branch ha hb
  apply (hi.pair (a.pair (b.pair (hf.pair (hm.pair hc))))).congr
  intro t
  change _ = (_,(z t).hub (orient (z t).B.o ((z t).raw (i t))).1,
    (z t).hub (orient (z t).B.o ((z t).raw (i t))).2,_,_,_)
  unfold orient
  split <;> rfl

theorem wire_entry (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).entry (.inl (w t))) := by
  have l := start_time (w := w) h hw
  have r := stop_time (w := w) h hw
  have c := cut_time (w := w) h hw
  have s := station_time (w := w) h hw h.orient
  have a := ((some_time l.fst).pair (.const none)).congr (fun t => ((z t).ends_eq (w t)).1)
  have b := ((some_time r.fst).pair (.const none)).congr (fun t => ((z t).ends_eq (w t)).2)
  have d := (cost_time (w := w) h hw).add l.snd
  refine entry_time (i := fun t => .inl (w t)) h ((some_time hw).pair (.const none))
    a ?_ (.const false) (amount_time (a := fun t => (w t).1) h hw.fst)
    (d.add (c.test.branch (.const 0) r.snd))
  apply (c.test.branch ((Runs.const none).pair (some_time s)) b).congr
  intro t
  change _ = (z t).hub (if (z t).cut (w t) then .inr ((z t).real (w t),(z t).B.o)
    else Clip.ends (A := (z t).B.routing) (w t) true)
  split <;> rfl

theorem post_entry (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).entry (.inr (.inl (w t)))) := by
  have r := stop_time (w := w) h hw
  have c := cut_time (w := w) h hw
  have s := station_time (w := w) h hw ((h.orient.test.branch (.const false) (.const true)).congr
    (f' := fun t => !(z t).B.o) (fun t => by cases (z t).B.o <;> rfl))
  have b := ((some_time r.fst).pair (.const none)).congr (fun t => ((z t).ends_eq (w t)).2)
  have a := amount_time (a := fun t => (w t).1) h hw.fst
  exact entry_time (i := fun t => .inr (.inl (w t))) h
    ((Runs.const none).pair (some_time ((some_time hw).pair (.const none))))
    ((Runs.const none).pair (some_time s)) b (.const false) (c.test.branch a (.const 0))
    (c.test.branch r.snd (.const 0))

end Region

end ATSP.Runtime.ReturnTime
