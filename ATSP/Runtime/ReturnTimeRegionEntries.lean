/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionRows

/-! # The gate rows and the full regional arc list -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open OptionGate (gid gid_inj pid)
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
variable {k : ∀ t, (z t).G}

theorem load_time (h : Readable e z) (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => (z t).D.load (k t)) := by
  let l := fun t => GateTape.items (Local.Port (V (z t).n))
  let p := fun t => (z t).D.p (k t).1
  have hn := h.core.graph.fst
  have a := (h.site (i := fun t => (k t).1) hk.fst).snd.snd
  have v := Runs.item l e (fun _ => pid)
  have f := OptionGate.vector_time (Ω := Cursor l) (p := fun u => p u.w)
    (j := fun u => (true,u.item,(k u.w).2)) hn.capture a.capture
    ((Runs.const true).pair (v.pair hk.snd.capture))
  refine h.scale.mul ?_
  apply (Runs.sum ((OptionGate.ports hn).map (fun t q => (p t).arrive q (k t).2) f)).congr
  intro t
  let o : Order (Local.Port (V (z t).n)) := inferInstance
  have eq : o.items.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
    List.mem_toFinset.mpr (o.full _)
  exact (List.sum_toFinset (fun q => (p t).arrive q (k t).2) o.nodup).symm.trans
    (congrArg (fun s => ∑ i ∈ s, (p t).arrive i (k t).2) eq)

theorem gate_entry (h : Readable e z) (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => (z t).entry (.inr (.inr (k t)))) := by
  have a := (h.site (i := fun t => (k t).1) hk.fst).snd.fst
  have c := GateTape.lookup (i := fun t => (k t).2) (a := fun _ => gid)
    (f := fun t => ((z t).a (k t).1).central) (fun _ => gid_inj) a.snd.snd.fst hk.snd
  have test : Runs e (fun t => decide ((k t).2 = Sum.inl none)) := by
    apply (hk.snd.equal (.const (none,none))).congr
    intro t
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    change gid (k t).2 = gid (m := (z t).n) (Sum.inl none) ↔ _
    exact gid_inj.eq_iff
  have port (b : Bool) : Runs e (fun t => (z t).hub (.inl (.inr (k t,b)))) :=
    (some_time ((Runs.const none).pair (some_time (hk.pair (.const b))))).pair (.const none)
  exact entry_time (i := fun t => .inr (.inr (k t))) h
    ((Runs.const none).pair (some_time ((Runs.const none).pair (some_time hk))))
    (port false) (port true) test (load_time (k := k) h hk) c

theorem entries_time (h : Readable e z) :
    Scan e (fun t => (z t).joints) (fun t => (z t).entry) := by
  let L := fun t => (z t).wires
  let K := fun t => (z t).keys
  have a := Runs.item L e (fun t => (z t).wire)
  have b := Runs.item K e (fun _ => key)
  have u := h.base (g := read L e (fun t => (z t).wire)) Cursor.w (Runs.input _).fst
  have v := h.base (g := read K e (fun _ => key)) Cursor.w (Runs.input _).fst
  apply either_time
  · exact (wires_time h).map _ (wire_entry (w := fun q => q.item) u a)
  · apply either_time
    · exact (wires_time h).map _ (post_entry (w := fun q => q.item) u a)
    · exact (keys_time h.order h.count).map _ (gate_entry (k := fun q => q.item) v b)

end Region

end ATSP.Runtime.ReturnTime
