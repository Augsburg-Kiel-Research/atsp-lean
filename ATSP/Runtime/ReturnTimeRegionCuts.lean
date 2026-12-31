/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionTask

/-! # Regional solver. Computing the ordered list of common packet boundaries -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

abbrev LabelID := (ℕ × ℕ) × ℚ
abbrev WireID := LabelID × ℕ
abbrev SlotID := ℕ × Bool × ℕ × ℕ

namespace Task
variable (z : Task)

abbrev slots :=
  (List.finRange z.m).product ([false,true].product (z.L.dedup.product z.L.dedup))

abbrev cuts := Return.cuts z.ord
abbrev wires := Return.wires z.ord
abbrev keys := (List.finRange z.m).product (Strips.order z.L)

def mark (i : Fin z.m × Bool × V z.n × V z.n) : SlotID :=
  (i.1.val,i.2.1,vertex z.n i.2.2.1,vertex z.n i.2.2.2)

def label (a : z.net.Label) : LabelID := ((vertex z.n a.1.1,vertex z.n a.1.2),a.2.val)
def wire (a : z.E) : WireID := (z.label a.1,a.2.val)

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}

theorem Readable.stages (h : Readable e z) : Runs e (fun t => (z t).stages) := h.count.plus h.count

theorem Readable.reindex (h : Readable e z) {Γ : Type} (p : Γ → Ω) :
    Readable (fun y => e (p y)) (fun y => z (p y)) :=
  h.base p (Runs.input _)

theorem marks_time (h : Readable e z) {i : ∀ t, Fin (z t).m × Bool × V (z t).n × V (z t).n}
    (hi : Runs e (fun t => (z t).mark (i t))) :
    Runs e (fun t => Strips.marks (Strips.order (z t).L) (z t).D
      (i t).1 (i t).2.1 (i t).2.2) := by
  let v := fun t => (i t).2.2
  have hp := (h.site (i := fun t => (i t).1) hi.fst).snd.snd
  have ha := OptionTape.flow_time (i := fun t => (v t).1) (j := fun t => (v t).2)
    h.graph hi.snd.snd.fst hi.snd.snd.snd
  exact tile_points (p := fun t => (z t).D.p (i t).1)
    (q := fun t => portAt (i t).2.1 true (v t)) (r := fun t => portAt (i t).2.1 false (v t))
    h.graph.fst h.order hp (portAt_time (v := v) hi.snd.fst hi.snd.snd true)
    (portAt_time (v := v) hi.snd.fst hi.snd.snd false) ha

theorem positions_time (h : Readable e z) :
    Runs e (fun t => Strips.positions (z t).L (z t).D) := by
  have a := dedup_time h.order
  let E := fun t => (z t).L.dedup.product (z t).L.dedup
  have b : Scan e E (fun t q => (vertex (z t).n q.1,vertex (z t).n q.2)) := Scan.product a a
  have q := Runs.item E e (fun t r => (vertex (z t).n r.1,vertex (z t).n r.2))
  have costs := b.map (fun t => (z t).x) (OptionTape.flow_time (Ω := Cursor E)
    (a := fun u => (z u.w).x) (i := fun u => u.item.1) (j := fun u => u.item.2)
    h.graph.capture q.fst q.snd)
  let W := fun t => (z t).slots
  have w : Scan e W (fun t => (z t).mark) :=
    Scan.product (GateTape.verts h.count) (Scan.product bool_time b)
  refine (Runs.const 0).cons (Runs.append costs (w.flatMap (fun t i =>
    Strips.marks (Strips.order (z t).L) (z t).D i.1 i.2.1 i.2.2) ?_))
  exact marks_time (Ω := Cursor W) (z := fun u => z u.w) (i := fun u => u.item)
    (h.base Cursor.w (Runs.input _).fst) (Runs.item _ _ _)

theorem cuts_time (h : Readable e z) :
    Scan e (fun t => (z t).cuts) (fun _ => Subtype.val) := by
  apply (positions_time h).dedup.congr
  intro t
  exact (List.attachWith_map_subtype_val _).symm

theorem wires_time (h : Readable e z) :
    Scan e (fun t => (z t).wires) (fun t => (z t).wire) := by
  have a := h.order
  exact Scan.product (Scan.product (Scan.product a a) (cuts_time h))
    (GateTape.verts ((h.count.plus h.count).plus (.const 1)))

end Region
end ATSP.Runtime.ReturnTime
