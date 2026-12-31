/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitCuts
public import ATSP.Runtime.DPSubset

/-! # Exact indices of ordinary vertices, packet copies, keys and wires -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact

open Turing.MultiTapeTM

private theorem idx_eq {I A : Type} [DecidableEq I] [DecidableEq A] (l : List I) (i : I)
    (a : I → A) (ha : Function.Injective a) : (l.map a).idxOf (a i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    simp [ha.eq_iff]

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}

theorem idx_time {I : Ω → Type} {A : Type} [∀ t, DecidableEq (I t)] [Code A] [DecidableEq A]
    {l : ∀ t, List (I t)} {a : ∀ t, I t → A} {i : ∀ t, I t}
    (hl : Scan e l a) (hi : Runs e (fun t => a t (i t))) (ha : ∀ t, Function.Injective (a t)) :
    Runs e (fun t => (l t).idxOf (i t)) :=
  ((Runs.pair hl hi).call (ComputableInPolyTime.idxOf code)).congr (fun t => idx_eq _ _ _ (ha t))

namespace Task
variable (z : Task)

abbrev v := z.L.dedup.length
abbrev packets := z.v * z.v * z.cuts.length
abbrev gates := z.m * (Strips.order z.L).length
abbrev stages := z.m + z.m
abbrev sites := z.v + z.packets * z.stages
abbrev vertices := z.sites + z.gates * 2
abbrev links := z.packets * (z.stages + 1)
abbrev arcs := z.links + z.gates
abbrev pIndex := Compile.packetIndex z.L z.full z.D
abbrev kIndex := Compile.keyIndex z.L z.full z.m
abbrev vIndex := Compile.vertexIndex z.L z.full z.D
abbrev aIndex := Compile.arcIndex z.L z.full z.D

end Task

namespace Readable

theorem v (h : Readable e z) : Runs e (fun t => (z t).v) := Scan.count (dedup_time h.order)
theorem packets (h : Readable e z) : Runs e (fun t => (z t).packets) :=
  (h.v.times h.v).times (Scan.count (cuts_time h))
theorem stages (h : Readable e z) : Runs e (fun t => (z t).stages) := h.count.plus h.count
theorem gates (h : Readable e z) : Runs e (fun t => (z t).gates) :=
  h.count.times (Scan.count (order_time h.order))
theorem sites (h : Readable e z) : Runs e (fun t => (z t).sites) :=
  h.v.plus (h.packets.times h.stages)
theorem vertices (h : Readable e z) : Runs e (fun t => (z t).vertices) :=
  h.sites.plus (h.gates.times (.const 2))
theorem links (h : Readable e z) : Runs e (fun t => (z t).links) :=
  h.packets.times (h.stages.plus (.const 1))
theorem arcs (h : Readable e z) : Runs e (fun t => (z t).arcs) := h.links.plus h.gates

theorem base (h : Readable e z) {i : ∀ t, Fin (z t).n} (hi : Runs e (fun t => (i t).val)) :
    Runs e (fun t => (Compile.baseIndex (z t).L (z t).full (i t)).val) :=
  idx_time (i := i) (dedup_time h.order) hi (fun _ => Fin.val_injective)

theorem packet (h : Readable e z) {a : ∀ t, (z t).net.Label}
    (ha : Runs e (fun t => (z t).label (a t))) :
    Runs e (fun t => ((z t).pIndex (a t)).val) :=
  (idx_time (i := fun t => (a t).2) (cuts_time h) ha.snd (fun _ => Subtype.val_injective)).plus
    ((Scan.count (cuts_time h)).times ((h.base (i := fun t => (a t).1.2) ha.fst.snd).plus
      (h.v.times (h.base (i := fun t => (a t).1.1) ha.fst.fst))))

theorem gate (h : Readable e z) {k : ∀ t, (z t).G}
    (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => ((z t).kIndex (k t)).val) :=
  (idx_time (i := fun t => (k t).2) (order_time h.order) hk.snd
    (fun _ => GateTape.gid_inj)).plus ((Scan.count (order_time h.order)).times hk.fst)

theorem wire (h : Readable e z) {w : ∀ t, (z t).E}
    (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => ((z t).aIndex (.inl (w t))).val) :=
  hw.snd.plus ((h.stages.plus (.const 1)).times (h.packet (a := fun t => (w t).1) hw.fst))

theorem inner (h : Readable e z) {k : ∀ t, (z t).G}
    (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => ((z t).aIndex (.inr (k t))).val) :=
  h.links.plus (h.gate (k := k) hk)

end Readable

end ATSP.Runtime.EulerCircuit
