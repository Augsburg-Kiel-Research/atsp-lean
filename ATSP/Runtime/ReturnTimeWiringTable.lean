/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWiringRows

/-! # Constructing the input of the flow solver and reading a regional arc -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Wiring

open Turing.MultiTapeTM

theorem row_time {Ω : Type} {R A B : Type} [Code R] [Code A] [Code B] [DecidableEq A]
    {e : Ω → R} {n : Ω → ℕ} {l : Ω → List A} {a : Ω → ArcRecord A B}
    (hn : Runs e n) (hl : Runs e l) (ha : Runs e a) :
    Runs e (fun t => row (n t) (l t) (a t)) := by
  have i := (hl.pair ha.snd.fst).call (ComputableInPolyTime.idxOf code)
  have j := (hl.pair ha.snd.snd.fst).call (ComputableInPolyTime.idxOf code)
  have k := ha.snd.snd.snd
  have low := k.fst.test.branch (.const (1 : ℚ)) (.const 0)
  have lim : Runs e (fun t => EulerStack.limit (n t)) :=
    ((Runs.const 3).times ((hn.times hn).plus hn)).plus (.const 1)
  have hi := (EulerStack.copies_time lim k.snd.fst).cast
  exact i.pair (j.pair (low.pair ((hi.sub low).pair k.snd.snd)))

theorem dedup_time {Ω R A : Type} [Code R] [Code A] [DecidableEq A] {e : Ω → R}
    {I : Ω → Type} [∀ t, DecidableEq (I t)] {l : ∀ t, List (I t)} {f : ∀ t, I t → A}
    (h : Scan e l f) (hinj : ∀ t, Function.Injective (f t)) :
    Scan e (fun t => (l t).dedup) f :=
  (Runs.dedup h).congr fun t => List.dedup_map_of_injective (hinj t) _

variable {Ω : Type} {R A B : Type} [Code R] [Code A] [Code B]
    {e : Ω → R} {z : Ω → Scene A B}

theorem internal_time {r : Ω → ArcRecord A B} (h : Runs e r) :
    Runs e (fun t => internal (r t)) :=
  ((some_time h.fst).pair (.const none)).pair
    (((some_time h.snd.fst).pair (.const none)).pair
      (((some_time h.snd.snd.fst).pair (.const none)).pair h.snd.snd.snd))

theorem external_time {r : Ω → TicketRecord A} (h : Runs e r) :
    Runs e (fun t => external (B := B) (r t)) :=
  ((Runs.const none).pair (some_time h.fst.fst)).pair h.fst.snd

namespace Visible

theorem base (h : Visible e z) {Γ S : Type} [Code S] {g : Γ → S}
    (p : Γ → Ω) (he : Runs g (fun y => e (p y))) : Visible g (fun y => z (p y)) :=
  ⟨h.available.base p he,h.nodes.base (p := p) he,h.arcs.base (p := p) he⟩

theorem vertices (h : Visible e z) :
    Scan e (fun t => (z t).vertices) (fun t => (z t).vert) :=
  either_time
    (h.nodes.map (fun t i => (z t).vert (.inl i))
      ((some_time (Runs.item _ _ _)).pair (.const none)))
    (h.available.ends.map (fun t i => (z t).vert (.inr i))
      ((Runs.const none).pair (some_time (Runs.item _ _ _))))

theorem records (h : Visible e z) :
    Scan e (fun t => (z t).labels) (fun t => (z t).record) :=
  either_time
    (h.arcs.map (fun t i => (z t).record (.inl i)) (internal_time (Runs.item _ _ _)))
    (h.available.info.map (fun t i => (z t).record (.inr i))
      ((external_time (B := B) (Runs.item _ _ _)).congr (fun u => (z u.w).record_right _)))

variable [DecidableEq A] [DecidableEq B]

theorem data (h : Visible e z) : Runs e (fun t => (z t).d) := by
  have v := dedup_time h.vertices (fun t => (z t).vert_inj)
  have a := dedup_time h.records (fun t => (z t).record_inj)
  exact ((Runs.count v).pair (Runs.select a
    (fun t => row (z t).q.n ((z t).vertices.dedup.map (z t).vert))
    (row_time h.available.core.graph.fst.capture v.capture Runs.slot))).congr (fun t => (z t).data_eq)

theorem labels (h : Visible e z) :
    Scan e (fun t => (z t).labels.dedup) (fun t => (z t).label) :=
  (dedup_time h.records (fun t => (z t).record_inj)).map (fun t => (z t).label)
    (Runs.item _ _ _).fst

theorem value (h : Visible e z) {i : ∀ t, (z t).J} (hi : Runs e (fun t => (z t).label (i t))) :
    Runs e (fun t => (z t).solution (i t)) := by
  have idx := ((Runs.pair h.labels hi).call (ComputableInPolyTime.idxOf code)).congr
    (fun t => (z t).label_index (i t))
  exact (FlowTape.value_time h.data idx).congr (fun t => (z t).value_eq (i t))

theorem regional_flow (h : Visible e z) :
    Query e (fun t => (z t).b) (fun t i => (z t).solution (.inl i)) := by
  constructor
  intro Γ S _ g p i hg hi
  exact (h.base p hg).value (i := fun y => .inl (i y)) ((some_time hi).pair (.const none))

end Visible
end Wiring

end ATSP.Runtime.ReturnTime
