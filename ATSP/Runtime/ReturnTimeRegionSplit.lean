/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionCodes
public import ATSP.Runtime.ReturnTimeRegionCapacity

/-! # The cut predicate and the toll retained on the central wire -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

namespace Task
variable (z : Task)

abbrev real (w : z.E) := z.B.realArc w
abbrev src (w : z.E) := (z.real w).1.getD z.q.t
abbrev dst (w : z.E) := (z.real w).2.getD z.q.t
abbrev crossing (w : z.E) := Return.crosses z.q.x (z.real w)
abbrev cut (w : z.E) := Return.splitAt z.B w

theorem center_iff (w : z.E) : w.2.val = z.m ↔ w.2 = z.B.center :=
  ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
variable {w : ∀ t, (z t).E}

theorem point_time {a : ∀ t, V (z t).n} (h : Readable e z)
    (ha : Runs e (fun t => vertex (z t).n (a t))) :
    Runs e (fun t => ((a t).getD (z t).q.t).val) :=
  ((optional_time ha).getD h.core.stop).congr fun t => by cases a t <;> rfl

theorem real_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => ((vertex (z t).n ((z t).real (w t)).1),
      vertex (z t).n ((z t).real (w t)).2)) := by
  apply (h.orient.test.branch (hw.fst.fst.snd.pair hw.fst.fst.fst) hw.fst.fst).congr
  intro t
  unfold Task.real Adjusted.realArc orient
  split <;> rfl

theorem station_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t)))
    {o : Ω → Bool} (ho : Runs e o) :
    Runs e (fun t => stationCode ((z t).real (w t),o t)) := by
  have a := real_time (w := w) h hw
  exact ((optional_time (a := fun t => ((z t).real (w t)).1) a.fst).pair
    (optional_time (a := fun t => ((z t).real (w t)).2) a.snd)).pair ho

theorem crossing_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).crossing (w t)) := by
  have a := real_time (w := w) h hw
  have x := point_time (a := fun t => ((z t).real (w t)).1) h a.fst
  have y := point_time (a := fun t => ((z t).real (w t)).2) h a.snd
  have r := region_time (v := fun t => (z t).src (w t)) h.core.graph x
  have i := (r.mem (i := fun t => (z t).dst (w t)) y).compl
  have d := (a.fst.equal (.const 0)).disj (a.snd.equal (.const 0))
  apply (d.branch (a.fst.equal a.snd).compl i).congr
  intro t
  unfold Task.crossing Task.src Task.dst
  rcases (z t).real (w t) with ⟨_|i,_|j⟩ <;> simp [Return.crosses]

theorem cut_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (z t).cut (w t)) := by
  have mid := (hw.snd.equal h.count).congr (f' := fun t => decide ((w t).2 = (z t).B.center))
    (fun t => decide_eq_decide.mpr ((z t).center_iff (w t)))
  exact mid.and (crossing_time (w := w) h hw)

theorem cost_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => (Return.clipped (z t).B).cost (w t)) := by
  have a := real_time (w := w) h hw
  have x := point_time (a := fun t => ((z t).real (w t)).1) h a.fst
  have y := point_time (a := fun t => ((z t).real (w t)).2) h a.snd
  have b := (Pricing.toll_time h.core.book x y).congr
    (fun t => (Pricing.tollAt_eq (z t).q.p {(z t).q.s,(z t).q.t}
      ((z t).src (w t)) ((z t).dst (w t))).trans (congrArg (fun c => c ((z t).src (w t))
        ((z t).dst (w t))) (Sparse.edge_eq _ _).symm))
  have d := (a.fst.equal (.const 0)).disj (a.snd.equal (.const 0))
  have g : Runs e (fun t => Return.arcToll (Sparse.edge (z t).q.p {(z t).q.s,(z t).q.t})
      ((z t).real (w t))) := by
    apply (d.branch (.const 0) b).congr
    intro t
    unfold Task.src Task.dst
    rcases (z t).real (w t) with ⟨_|i,_|j⟩ <;> simp [Return.arcToll]
  apply (((hw.snd.equal h.count).conj (crossing_time (w := w) h hw).test.compl).branch g
    (.const 0)).congr
  intro t
  exact if_congr (and_congr ((z t).center_iff _) Iff.rfl) rfl rfl

end Region

end ATSP.Runtime.ReturnTime
