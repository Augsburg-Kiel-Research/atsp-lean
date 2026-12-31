/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketPorts

/-! # The external, direct and two component-gate tickets -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Available
variable {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R} {z : Ω → Packet A}
    {a : ∀ t, (z t).X}

theorem first_record (h : Available e z) :
    Runs e (fun t => (z t).info (.inl none)) := by
  have x := h.station.get (i := fun t => (first (z t).s,false))
    (((Runs.const none).pair (some_time h.core.start)).pair (.const false))
  have y := h.station.get (i := fun t => (last (z t).t,true))
    (((some_time h.core.stop).pair (.const none)).pair (.const true))
  have path := h.shortest (i := fun t => (z t).t) (j := fun t => (z t).t)
    h.core.stop h.core.stop
  exact ((Runs.const ((0,default,default) : TicketID)).pair
    (((some_time x).pair (.const none)).pair (((some_time y).pair (.const none)).pair
      ((Runs.const false).pair (h.scale.pair (.const 0)))))).pair (h.core.stop.pair path)

theorem direct_record (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => (z t).info (.inl (some (a t)))) := by
  have m := (h.core.exitMass (fun t => (z t).feas)
    (v := fun t => (a t).1.val) ha.fst).get (i := fun t => (a t).2) ha.snd
  have f := ((Runs.const 2).mul m).sub (h.ready.portion.get (i := a) ha)
  have path := h.shortest (i := fun t => (a t).2.val.1.val)
    (j := fun t => Return.enter (some (a t))) ha.snd.fst (h.enter_time (a := a) ha)
  have k := (Runs.const 1).pair (ha.pair (.const (default : Port)))
  exact (k.pair ((h.departing (a := a) ha).pair ((h.arriving (a := a) ha).pair
    ((final_exit (a := a) ha).pair (f.pair (h.toll_time (a := a) ha)))))).pair
      (ha.snd.fst.pair path)

theorem entry_record (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => (z t).info (.inr (.inl (a t)))) := by
  let v := fun t => (a t).1
  let b := fun t => ((z t).P.middle (v t)).start
  have hb := (h.ready.middle.get (i := v) ha.fst).fst
  have c := (h.core.cost (fun t => (z t).H.nonneg) ha.fst).get
    (i := fun t => ((a t).2.val.1,b t)) (ha.snd.fst.pair hb)
  have f := h.ready.portion.get (i := a) ha
  have path := h.shortest (i := fun t => (a t).2.val.1.val)
    (j := fun t => (b t).val) ha.snd.fst hb
  have k := (Runs.const 2).pair (ha.pair (.const (default : Port)))
  have y := (Runs.const (none : Option A)).pair (some_time (ha.fst.pair (.const false)))
  exact (k.pair ((h.departing (a := a) ha).pair (y.pair
    ((Runs.const false).pair (f.pair c))))).pair (ha.snd.fst.pair path)

theorem exit_record (h : Available e z) (ha : Runs e (fun t => crossCode (a t))) :
    Runs e (fun t => (z t).info (.inr (.inr (.inl (a t))))) := by
  let v := fun t => (z t).C.next (a t).1
  let b := fun t => ((z t).P.middle (v t)).stop
  have hv := h.next_time (a := a) ha
  have hb := (h.ready.middle.get (i := v) hv).snd.fst
  have hm := pair_time (r := fun t => (a t).1) (a := fun t => (a t).2)
    (feas := fun t => (z t).feas) h.core.graph h.roots h.core.start h.core.stop
    ha.fst ha.snd (fun t => (z t).rep)
  have c := (h.core.cost (fun t => (z t).H.nonneg) hv).get
    (i := fun t => (b t,((z t).C.pair (a t).1 (a t).2).val.1)) (hb.pair hm.fst)
  have f := h.ready.portion.get (i := a) ha
  have path := h.shortest (i := fun t => (b t).val)
    (j := fun t => Return.enter (some (a t))) hb (h.enter_time (a := a) ha)
  have k := (Runs.const 3).pair (ha.pair (.const (default : Port)))
  have x := (Runs.const (none : Option A)).pair (some_time (hv.pair (.const true)))
  exact (k.pair (x.pair ((h.arriving (a := a) ha).pair
    ((Runs.const false).pair (f.pair c))))).pair (hb.pair path)

end Available

end ATSP.Runtime.ReturnTime
