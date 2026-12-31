/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionExpansion
public import ATSP.Runtime.ReturnTimeRegionContacts
public import ATSP.Runtime.ReturnTimeRegionEntries

/-! # The prescribed records for all wires, end stations and local gates -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

namespace Task

abbrev records (z : Task) := Return.records z.B z.q.L z.wires

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
variable {f : ∀ t, (z t).B.Z} {k : ∀ t, (z t).G}

theorem gate_path_time (h : Readable e z) (hf : Flow (z := z) e f)
    (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => partCode ((z t).records (f t) (.inr (.inr (k t))))) := by
  let a := fun t => (z t).arrival (f t) (k t)
  let b := fun t => (z t).departure (f t) (k t)
  have ha := arrival_time (z := z) (f := f) (k := k) h hf hk
  have hb := departure_time (z := z) (f := f) (k := k) h hf hk
  have hd := host_time (z := z) (f := f) (k := k) h hf hk
  have l := expanded (k := k) (a := a) (b := b) h hk ha hb hd
  have v := projected (a := a) h ha l
  have x := point_time (a := a) h ha
  have y := point_time (a := b) h hb
  have p : Runs e (fun t => (endsAt (z t).q.t (z t).B.o (a t) (b t)).1.val) := by
    apply (h.orient.test.branch y x).congr
    intro t
    unfold endsAt orient
    split <;> rfl
  exact p.pair v

theorem records_time (h : Readable e z) (hf : Flow (z := z) e f) :
    Scan e (fun t => (z t).joints) (fun t j => partCode ((z t).records (f t) j)) := by
  let L := fun t => (z t).wires
  let K := fun t => (z t).keys
  have a := Runs.item L e (fun t => (z t).wire)
  have b := Runs.item K e (fun _ => key)
  have u := h.base (g := read L e (fun t => (z t).wire)) Cursor.w (Runs.input _).fst
  have v := h.base (g := read K e (fun _ => key)) Cursor.w (Runs.input _).fst
  have g := hf.base (g := read K e (fun _ => key)) Cursor.w (Runs.input _).fst
  have hh := gate_path_time (Ω := Cursor K) (z := fun q => z q.w) (f := fun q => f q.w)
    (k := fun q => q.item) v g b
  have hw := wire_path_time (Ω := Cursor L) (z := fun q => z q.w) (w := fun q => q.item) u a
  have hp := post_path_time (Ω := Cursor L) (z := fun q => z q.w) (w := fun q => q.item) u a
  apply either_time
  · exact (wires_time h).map _ hw
  · apply either_time
    · exact (wires_time h).map _ hp
    · exact (keys_time h.order h.count).map _ hh

end Region

end ATSP.Runtime.ReturnTime
