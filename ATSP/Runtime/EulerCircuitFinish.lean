/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitData

/-! # Constructing the records for the exact ordered tour from the solved circuit -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact

open Network EulerStack

namespace Task
variable (z : Task)

abbrev wireRecord := EulerRecord.wire key z.C z.solved
abbrev gateRecord := EulerRecord.gate key z.f z.a (z.solved ∘ Sum.inr)
abbrev records (r u : Fin z.n) (l : List (Fin z.n)) :=
  EulerRecord.records (f := z.f) key z.L r u l z.wires z.keys z.C z.a z.solved
abbrev tour (r u : Fin z.n) (l : List (Fin z.n)) :=
  Ordered.tour z.L z.full z.D z.a (Sparse.edge_eq z.p z.B) r u l

theorem finish_eq (r u : Fin z.n) (l : List (Fin z.n)) :
    EulerRecord.finish (z.records r u l) = (z.tour r u l).map Fin.val := by
  have hc : z.C = z.net.program (ATSP.Path.toll (prices z.p z.B)) z.a :=
    Ordered.program_eq z.L z.full z.D z.a (Sparse.edge_eq z.p z.B)
  exact EulerRecord.finish_eq (f := z.f) (D := z.net) (ks := z.keys) key hc
    (Ordered.index z.L z.full z.D) (Ordered.wires_full z.L z.full z.D)
    (Ordered.wires_nodup _ _ _) ((List.nodup_finRange _).product (Strips.order_nodup _))
    (fun k => List.mem_product.mpr ⟨List.mem_finRange _,Strips.order_full z.full _⟩)
    z.full r u l z.bound z.scale

theorem wire_eq (w : z.E) :
    (((atGate key (z.net.line.wire w).1,atGate key (z.net.line.wire w).2),
      z.solved (.inl w)),((Placement.left z.net w).val,(Placement.right z.net w).val),
      decide (w.2.val = z.m)) = z.wireRecord w := by
  have he : z.C.edge (.inl w) =
      (port true (z.net.line.wire w).1,port false (z.net.line.wire w).2) := rfl
  simp only [wireRecord,EulerRecord.wire,he,Placement.unsplit_port]
  have hi : (w.2.val = z.m) ↔ w.2 = Layout.center z.m := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [hi]

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task} {w : ∀ t, (z t).E} {k : ∀ t, (z t).G}

theorem wire_record (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).wireRecord (w t)) := by
  have a := (first_time (w := w) h hw).pair (second_time (w := w) h hw)
  have f := solved_time (a := fun t => .inl (w t)) h (h.wire (w := w) hw)
  have b := (left_time (w := w) h hw).pair (right_time (w := w) h hw)
  exact ((a.pair f).pair (b.pair (hw.snd.equal h.count))).congr fun t => (z t).wire_eq (w t)

theorem gate_record (h : Readable e z) (hk : Runs e (fun t => key (k t))) :
    Runs e (fun t => (z t).gateRecord (k t)) := by
  have f := solved_time (a := fun t => .inr (k t)) h (h.inner (k := k) hk)
  let s := fun t => ((k t).1,swing (Fin (z t).n))
  have hs : Runs e (fun t => key (s t)) := hk.fst.pair (.const (some true,none))
  have hc : Runs e (fun t => key ((k t).1,core (Fin (z t).n))) := hk.fst.pair (.const (none,none))
  have g := solved_time (a := fun t => .inr (s t)) h (h.inner (k := s) hs)
  have n := h.node (i := fun t => (k t).1) hk.fst
  have b := (h.site (i := fun t => (k t).1) hk.fst).snd.fst.snd.snd.snd.fst
  exact (hk.pair f).pair (n.pair ((hs.pair hc).pair (b.pair g)))

theorem tour_time (h : Readable e z) {r u : ∀ t, Fin (z t).n} {l : ∀ t, List (Fin (z t).n)}
    (hr : Runs e (fun t => (r t).val)) (hu : Runs e (fun t => (u t).val)) (hl : HasOrder e l) :
    HasOrder e (fun t => (z t).tour (r t) (u t) (l t)) := by
  let W := fun t => (z t).wires
  let K := fun t => (z t).keys
  have left := (wires_time h).map (fun t => (z t).wireRecord)
    (wire_record (Ω := Cursor W) (z := fun q => z q.w) (w := fun q => q.item)
      h.capture (Runs.item _ _ _))
  have right := (keys_time h.order h.count).map (fun t => (z t).gateRecord)
    (gate_record (Ω := Cursor K) (z := fun q => z q.w) (k := fun q => q.item)
      h.capture (Runs.item _ _ _))
  have a : Runs e (fun t => (z t).records (r t) (u t) (l t)) :=
    h.fst.pair ((hr.pair (hu.pair hl)).pair (Runs.pair left right))
  exact (a.call (EulerRecord.finish_time (J := ID))).congr (fun _ => Task.finish_eq _ _ _ _)

end ATSP.Runtime.EulerCircuit
