/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionPaths
public import ATSP.Runtime.ReturnTimeDistance
public import ATSP.Runtime.EulerAttach
public import ATSP.Runtime.EulerTrim

/-! # Expanding a gate traversal in a marked region and projecting its orientation -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open EulerPaths

namespace Task
variable (z : Task)
abbrev link (k : z.G) (a b : V z.n) (d : Bool) :=
  Expand.expand z.L z.x (z.f k.1).zone z.edge (z.f k.1).i (z.f k.1).j (z.f k.1).l a b d
end Task

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
variable {a b : ∀ t, V (z t).n} {k : ∀ t, (z t).G} {d : Ω → Bool}
    {l : ∀ t, List (V (z t).n)}

theorem expanded (h : Readable e z) (hk : Runs e (fun t => key (k t)))
    (ha : Runs e (fun t => vertex (z t).n (a t))) (hb : Runs e (fun t => vertex (z t).n (b t)))
    (hd : Runs e d) :
    HasOrder e (fun t => (z t).link (k t) (a t) (b t) (d t)) := by
  have v := OptionTape.record_time (G := fun t => (z t).B.F) (I := fun t => (k t).1)
    h.records hk.fst
  have w := v.snd.snd.snd.snd
  have n := h.graph.fst.plus (.const 1)
  have hc : Runs e (fun t => Fintype.card (V (z t).n)) :=
    n.congr (fun _ => by rw [Fintype.card_option,Fintype.card_fin])
  apply (EulerPaths.link_time h.order (primal_time n h.graph.snd) v.snd.fst
    (toll_grid_time n h.prices) hc w.fst w.snd.fst w.snd.snd ha hb hd).congr
  intro t
  exact link_eq (f := vertex (z t).n) (x := (z t).x) (c := (z t).edge)
    (D := ((z t).f (k t).1).zone) (OptionTape.grid_flow (z t).x)
    (packed_mem (vertex (z t).n) _) (fun i j => (OptionTape.grid_cost _ i j).trans
      (marks_toll (z t).q.x (z t).q.D (z t).q.p (z t).q.s (z t).q.t i j))
    _ _ _ _ _ _ _

theorem projected (h : Readable e z) (ha : Runs e (fun t => vertex (z t).n (a t)))
    (hl : HasOrder e l) :
    Reach.HasOrder e (fun t => Return.projectWalk (z t).q.t (z t).B.o (a t) (l t)) := by
  have v : HasOrder e (fun t => if (z t).B.o then ((a t) :: (l t)).reverse.tail else l t) := by
    apply (h.orient.test.branch (ha.cons hl).reverse.tail hl).congr
    intro t
    by_cases g : (z t).B.o = true <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_tail,List.map_reverse,List.map_cons]
  refine v.mapTo (J := fun t => Fin (z t).n) (fun t i => i.getD (z t).q.t)
    (fun t => Pricing.vertex (z t).n) ?_
  let L : ∀ t, List (V (z t).n) := fun t => if (z t).B.o then ((a t) :: (l t)).reverse.tail else l t
  exact point_time (Ω := Cursor L) (a := fun q => q.item) (h.base Cursor.w (Runs.input _).fst) (Runs.item _ _ _)

end Region

end ATSP.Runtime.ReturnTime
