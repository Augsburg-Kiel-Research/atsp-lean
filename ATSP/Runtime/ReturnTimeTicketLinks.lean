/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketPorts

/-! # The prescribed middle walks and the couplings across consecutive components -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Available
variable {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R} {z : Ω → Packet A}
    {v : ∀ t, (z t).D} {a : ∀ t, (z t).M}

theorem middle_record (h : Available e z) (hv : Runs e (fun t => (v t).val.val)) :
    Runs e (fun t => (z t).info (.inr (.inr (.inr (.inl (v t)))))) := by
  let m := fun t => (z t).P.middle (v t)
  have hm := h.ready.middle.get (i := v) hv
  have toll := EulerPaths.charge_time (EulerPaths.toll_grid_time h.core.graph.fst h.core.book)
    hm.fst hm.snd.snd
  have ht := toll.congr (f' := fun t => Network.charge
    (Sparse.edge (z t).p {(z t).s,(z t).t}) (m t).start.val (m t).path)
    (fun t => EulerPaths.fee_map (f := vertex (z t).n) (EulerPaths.grid_toll _ _) _ _)
  have x := (Runs.const (none : Option A)).pair (some_time (hv.pair (.const false)))
  have y := (Runs.const (none : Option A)).pair (some_time (hv.pair (.const true)))
  have k := (Runs.const 4).pair ((hv.pair (.const (default : Port))).pair (.const (default : Port)))
  exact (k.pair (x.pair (y.pair ((Runs.const true).pair ((Runs.const 1).pair ht))))).pair
    (hm.fst.pair hm.snd.snd)

theorem diameter_time (h : Available e z) (hv : Runs e (fun t => (v t).val.val)) :
    Runs e (fun t => Return.diameter (z t).T (z t).full (v t).val) := by
  let q := fun t => Return.extreme (z t).T (z t).full (v t).val
  have hq := extreme_time (fun t => (z t).H) (v := fun t => (v t).val)
    h.core.graph h.core.heights h.core.start h.core.stop hv
  have m := h.core.route (fun t => (z t).H) (v := fun t => (v t).val)
    (i := fun t => (q t).1) (j := fun t => (q t).2) hv hq.fst hq.snd
  exact covered_time (p := fun t => (z t).p) (B := fun t => {(z t).s,(z t).t})
    (v := fun t => (q t).1.val) (l := fun t => ((z t).T.route (v t).val (q t)).path)
    h.core.book m.fst m.snd.snd

theorem coupling_record (h : Available e z) (ha : Runs e (fun t => coupleCode (a t))) :
    Runs e (fun t => (z t).info (.inr (.inr (.inr (.inr (a t)))))) := by
  let c := fun t => (a t).1
  let v := fun t => (z t).C.next (c t).1
  have hv := h.next_time (a := c) ha.fst
  have hm := (h.core.exitMass (fun t => (z t).feas)
    (v := fun t => (c t).1.val) ha.fst.fst).get (i := fun t => (c t).2) ha.fst.snd
  have hn := (h.core.exitMass (fun t => (z t).feas)
    (v := fun t => (v t).val) hv).get (i := fun t => (a t).2) ha.snd
  have f := ((h.scale.sub (.const 2)).mul hm).mul hn
  have x := h.departing (a := fun t => ⟨v t,(a t).2⟩) (hv.pair ha.snd)
  have y := h.arriving (a := c) ha.fst
  have path := h.shortest (i := fun t => (a t).2.val.1.val)
    (j := fun t => Return.enter (some (c t))) ha.snd.fst (h.enter_time (a := c) ha.fst)
  exact (((Runs.const 5).pair ha).pair (x.pair (y.pair
    ((Runs.const false).pair (f.pair (h.diameter_time (v := v) hv)))))).pair
    (ha.snd.fst.pair path)

end Available

end ATSP.Runtime.ReturnTime
