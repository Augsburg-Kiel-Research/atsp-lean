/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionStripPlan
public import ATSP.Runtime.ReturnTimeWiring
public import ATSP.Runtime.ReturnTimeMarks
public import ATSP.Runtime.ReturnRegional
public import ATSP.Runtime.OptionRecords

/-! # Visible input of a paid regional ledger -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

structure Task where
  q : Packet Unit
  τ : ℚ
  B : Adjusted q.P (Compact.prices q.p {q.s,q.t}) q.σ τ
  ord : Return.OrderedData q.full B

namespace Task
variable (z : Task)

abbrev n := z.q.n
abbrev m := z.B.n
abbrev L := Return.enlarged z.q.L
abbrev full := Return.enlarged_full z.q.full
abbrev x := directed z.B.o z.q.feas
abbrev D := z.B.D
abbrev net := z.D
abbrev E := z.B.E
abbrev G := z.B.G
abbrev U := z.B.U
abbrev f := z.B.f
abbrev a := z.B.a
abbrev σ := z.q.σ
abbrev stages := z.m + z.m
abbrev book := marks z.q.x z.q.D z.q.p z.q.s z.q.t
abbrev edge := Return.markedEdge z.q.x z.q.D z.q.p z.q.s z.q.t

def site (i : Fin z.m) :=
  (OptionTape.vector (z.D.φ i),OptionGate.rates (z.a i),OptionGate.plan (z.D.p i))

end Task

structure Readable {Ω : Type} {R : Type} [Code R] (e : Ω → R) (z : Ω → Task) : Prop where
  core : Core e (fun t => (z t).q.x) (fun t => (z t).q.p) (fun t => (z t).q.s)
    (fun t => (z t).q.t)
  roots : Pricing.HasVertices e (fun t => (z t).q.D)
  scale : Runs e (fun t => (z t).σ)
  orient : Runs e (fun t => (z t).B.o)
  records : OptionTape.HasRecords e (fun t => (z t).B.F)
  sites : Scan e (fun t => List.finRange (z t).m) (fun t => (z t).site)

namespace Readable
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}

theorem base (h : Readable e z) {Γ S : Type} [Code S] {g : Γ → S}
    (p : Γ → Ω) (he : Runs g (fun y => e (p y))) : Readable g (fun y => z (p y)) :=
  ⟨h.core.base p he,h.roots.base (p := p) he,h.scale.base (p := p) he,
    h.orient.base (p := p) he,h.records.base (p := p) he,h.sites.base (p := p) he⟩

theorem order (h : Readable e z) : HasOrder e (fun t => (z t).L) :=
  extended_time h.core.graph.fst

theorem graph (h : Readable e z) : HasGraph e (fun t => (z t).x) := by
  have g := subdivide_time h.core.graph h.core.start h.core.stop
  apply (h.orient.test.branch (OptionTape.transpose_time g) g).congr
  intro t
  change _ = (_,OptionTape.vector (directed (z t).B.o (z t).q.feas))
  cases (z t).B.o <;> rfl

theorem prices (h : Readable e z) : Runs e (fun t => (z t).book) := h.core.marks h.roots

theorem count (h : Readable e z) : Runs e (fun t => (z t).m) := OptionTape.count_time h.records

theorem site (h : Readable e z) {i : ∀ t, Fin (z t).m} (hi : Runs e (fun t => (i t).val)) :
    Runs e (fun t => (z t).site (i t)) := by
  apply (h.sites.get hi (fun _ => by simp)).congr
  intro t
  simp

end Readable
end Region

end ATSP.Runtime.ReturnTime
