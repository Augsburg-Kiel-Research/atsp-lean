/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionRows

/-! # Reconstructing the physical part of a regional arc -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
variable {w : ∀ t, (z t).E}

theorem wire_ends_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => ((Return.wireEnds (z t).B (w t)).1.val,
      (Return.wireEnds (z t).B (w t)).2.val)) := by
  have a := point_time (a := fun t => Placement.left (z t).D (w t))
    h (left_time (w := w) h hw)
  have b := point_time (a := fun t => Placement.right (z t).D (w t))
    h (right_time (w := w) h hw)
  have c := (cut_time (w := w) h hw).test.branch a b
  apply (h.orient.test.branch (c.pair a) (a.pair c)).congr
  intro t
  simp only [Return.wireEnds,orient,Task.cut]
  split <;> split <;> rfl

theorem wire_path_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => partCode (Return.wirePath (z t).B (z t).q.L (w t))) := by
  have a := wire_ends_time (w := w) h hw
  have g := h.core.graph
  have s := EulerPaths.numbered_time (x := fun t => (z t).q.x) (D := fun _ => Finset.univ)
    (p := fun t => (z t).q.p) (B := fun t => {(z t).q.s,(z t).q.t})
    (s := fun t => (Return.wireEnds (z t).B (w t)).1)
    (t := fun t => (Return.wireEnds (z t).B (w t)).2)
    g.fst (EulerPaths.fin_order g.fst) g.snd (Pricing.vertices g.fst) h.core.book a.fst a.snd
  apply (a.fst.pair (s.getD (.const []))).congr
  intro t
  simp only [Return.wirePath,partCode,Expand.leg]
  cases Paths.shortest (z t).q.L (z t).q.x Finset.univ
    (Sparse.edge (z t).q.p {(z t).q.s,(z t).q.t}) (Return.wireEnds (z t).B (w t)).1
      (Return.wireEnds (z t).B (w t)).2 <;> rfl

theorem post_path_time (h : Readable e z) (hw : Runs e (fun t => (z t).wire (w t))) :
    Runs e (fun t => partCode (Return.postPath (z t).B (w t))) := by
  have a := real_time (w := w) h hw
  have x := point_time (a := fun t => ((z t).real (w t)).1) h a.fst
  have y := point_time (a := fun t => ((z t).real (w t)).2) h a.snd
  apply ((h.orient.test.branch x y).pair (.const [])).congr
  intro t
  simp only [partCode,Return.postPath,Rooted.locate,Task.real]
  cases (z t).B.o <;> rfl

end Region

end ATSP.Runtime.ReturnTime
