/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWiringOutput
public import ATSP.Runtime.OwnerTime

/-! # The polynomial machine for splicing and open traversal -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Wiring

namespace Visible
variable {Ω : Type} {R A B : Type} [Code R] [Code A] [Code B] [DecidableEq A] [DecidableEq B]
    {e : Ω → R} {z : Ω → Scene A B}

omit [DecidableEq A] [DecidableEq B] in
theorem segments (h : Visible e z)
    (hr : Scan e (fun t => (z t).es) (fun t i => partCode ((z t).parts (.inl i)))) :
    Scan e (fun t => (z t).labels) (fun t => (z t).segment) := by
  apply either_time
  · refine (zip_scan h.arcs hr).map (fun t i => (z t).segment (.inl i)) ?_
    have a := Runs.item (fun t => (z t).es) e (fun t i =>
      ((z t).region i,partCode ((z t).parts (.inl i))))
    exact ((some_time a.fst.fst).pair (.const none)).pair a.snd
  · refine h.available.info.map (fun t i => (z t).segment (.inr i)) ?_
    have a := Runs.item (fun t => (z t).q.tickets) e (fun t => (z t).q.info)
    exact ((Runs.const none).pair (some_time a.fst.fst)).pair a.snd

theorem visits (h : Visible e z) {i : ∀ t, (z t).J}
    (hi : Runs e (fun t => (z t).segment (i t))) :
    Runs e (fun t => (z t).visits (i t)) := by
  have r : Runs e (fun t => (z t).label (z t).r) :=
    (Runs.const none).pair (some_time h.available.closing)
  have f := h.value (i := i) hi.fst
  have k : Runs e (fun t => omitClosing (z t).solution (z t).r (i t)) := by
    apply ((hi.fst.equal r).branch (.const 0) f).congr
    intro t
    exact if_congr (z t).label_inj.eq_iff rfl rfl
  exact k.pair hi.snd

theorem output (h : Visible e z)
    (hr : Scan e (fun t => (z t).es) (fun t i => partCode ((z t).parts (.inl i)))) :
    Reach.HasOrder e (fun t => (z t).output) := by
  have l := dedup_time (h.segments hr) (fun t => (z t).segment_inj)
  have a := l.map (fun t => (z t).visits)
    (visits (Ω := Cursor (fun t => (z t).labels.dedup))
      (z := fun q => z q.w) (i := fun q => q.item)
      (h.base Cursor.w (Runs.input _).fst) (Runs.item _ _ _))
  have g := h.available.core
  have o := EulerPaths.fin_order g.graph.fst
  have w := (Runs.pair o (g.start.pair (g.stop.pair
    (g.start.pair ((Runs.const []).pair a))))).congr (fun t => (z t).input_eq)
  exact (w.call EulerStack.execute_time).congr (fun t => (z t).output_eq)

end Visible
end Wiring

end ATSP.Runtime.ReturnTime
