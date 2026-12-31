/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionRows
public import ATSP.Runtime.EulerContactTime

/-! # The gate contacts after clipping and rounding -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open EulerStack

namespace Task
variable (z : Task) (f : z.B.Z)

abbrev left := Clip.left f
abbrev right (w : z.E) := if z.cut w then f (.inr (.inl w)) else f (.inl w)
abbrev incoming := EulerStack.incidence (vertex z.n) key (fun i => (z.net.line.wire i).2)
  (z.right f) (Placement.right z.net) z.wires
abbrev outgoing := EulerStack.incidence (vertex z.n) key (fun i => (z.net.line.wire i).1)
  (z.left f) (Placement.left z.net) z.wires
abbrev arrival := Return.arrival z.B f z.wires
abbrev departure := Return.departure z.B f z.wires
abbrev host (k : z.G) := decide (k.2 = Adjusted.host (B := z.B) f k.1)

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
variable {f : ∀ t, (z t).B.Z} {k : ∀ t, (z t).G} {w : ∀ t, (z t).E}

abbrev Flow (e : Ω → R) {z : Ω → Task} (f : ∀ t, (z t).B.Z) :=
  Query e (fun t => (z t).joint) f

theorem left_flow (hf : Flow (z := z) e f) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).left (f t) (w t)) :=
  hf.get (i := fun t => .inl (w t)) ((some_time hw).pair (.const none))

theorem right_flow (h : Readable e z) (hf : Flow (z := z) e f)
    (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).right (f t) (w t)) :=
  (cut_time (w := w) h hw).test.branch
    (hf.get (i := fun t => .inr (.inl (w t)))
      ((Runs.const none).pair (some_time ((some_time hw).pair (.const none)))))
    (left_flow (z := z) (w := w) hf hw)

theorem incoming_time (h : Readable e z) (hf : Flow (z := z) e f) :
    Runs e (fun t => (z t).incoming (f t)) := by
  let L := fun t => (z t).wires
  let a := fun t => (z t).wire
  have hw := Runs.item L e a
  have u := h.base (g := read L e a) Cursor.w (Runs.input _).fst
  have g := hf.base (g := read L e a) Cursor.w (Runs.input _).fst
  have q := right_flow (Ω := Cursor L) (e := read L e a) (z := fun t => z t.w)
    (f := fun t => f t.w) (w := fun t => t.item) u g hw
  have b := second_time (Ω := Cursor L) (w := fun t => t.item) u hw
  have c := right_time (Ω := Cursor L) (w := fun t => t.item) u hw
  exact Scan.map (wires_time h) (fun t w =>
    (atGate key ((z t).net.line.wire w).2,(z t).right (f t) w,
      vertex (z t).n (Placement.right (z t).net w))) (b.pair (q.pair c))

theorem outgoing_time (h : Readable e z) (hf : Flow (z := z) e f) :
    Runs e (fun t => (z t).outgoing (f t)) := by
  let L := fun t => (z t).wires
  let a := fun t => (z t).wire
  have hw := Runs.item L e a
  have u := h.base (g := read L e a) Cursor.w (Runs.input _).fst
  have g := hf.base (g := read L e a) Cursor.w (Runs.input _).fst
  refine Scan.map (wires_time h) _ ?_
  exact (first_time (w := fun q => q.item) u hw).pair
    ((left_flow (Ω := Cursor L) (z := fun q => z q.w) (w := fun q => q.item) g hw).pair
      (left_time (w := fun q => q.item) u hw))

theorem arrival_time (h : Readable e z) (hf : Flow (z := z) e f)
    (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => vertex (z t).n ((z t).arrival (f t) (k t))) :=
  (endpoint_time (.const 0) hk (incoming_time h hf)).congr (fun t =>
    endpoint_eq (vertex (z t).n) key (fun i => ((z t).net.line.wire i).2) ((z t).right (f t))
      (Placement.right (z t).net) none (z t).wires (k t))

theorem departure_time (h : Readable e z) (hf : Flow (z := z) e f)
    (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => vertex (z t).n ((z t).departure (f t) (k t))) :=
  (endpoint_time (.const 0) hk (outgoing_time h hf)).congr (fun t =>
    endpoint_eq (vertex (z t).n) key (fun i => ((z t).net.line.wire i).1) ((z t).left (f t))
      (Placement.left (z t).net) none (z t).wires (k t))

theorem host_time (h : Readable e z) (hf : Flow (z := z) e f)
    (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => (z t).host (f t) (k t)) := by
  have b := (h.site (i := fun t => (k t).1) hk.fst).snd.fst.snd.snd.snd.fst
  have hs : Runs e (fun t => key ((k t).1,swing (V (z t).n))) := hk.fst.pair (.const (some true,none))
  have g := hf.get (i := fun t => .inr (.inr ((k t).1,swing (V (z t).n))))
    ((Runs.const none).pair (some_time ((Runs.const none).pair (some_time hs))))
  have m := b.and (g.equal (.const 0)).compl
  have a : Runs e (fun t => OptionGate.gid (Adjusted.host (B := (z t).B) (f t) (k t).1)) := by
    apply (m.test.branch (.const (some true,none)) (.const (none,none))).congr
    intro t
    unfold Adjusted.host Tariff.host Adjusted.used Clip.gateFlow
    rw [apply_ite OptionGate.gid]
    exact if_congr Iff.rfl rfl rfl
  exact (hk.snd.equal a).congr fun t => decide_eq_decide.mpr OptionGate.gid_inj.eq_iff

end Region

end ATSP.Runtime.ReturnTime
