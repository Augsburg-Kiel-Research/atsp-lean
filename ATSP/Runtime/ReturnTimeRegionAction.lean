/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionCuts
public import ATSP.Runtime.EulerContact

/-! # Regional solver. The gate action at a numbered stage of a physical wire -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open Network.Stages EulerStack

namespace Task
variable (z : Task)

def stage (j : Fin z.stages) : Fin z.m :=
  if h : j.val < z.m then (⟨j.val,h⟩ : Fin z.m).rev else ⟨j.val - z.m,by have := j.isLt; unfold stages at *; omega⟩

theorem stage_eq (a : z.net.Label) (j : Fin z.stages) :
    z.net.line.action a j =
      tag (z.stage j) (z.net.chooseGate (z.stage j) (decide (z.m ≤ j.val)) a) := by
  induction j using Fin.addCases with
  | left i =>
    have h : ¬z.m ≤ i.val := not_le.mpr i.isLt
    simp [Scaled.Ledger.line,stage,i.isLt,h]
  | right i =>

    rw [z.net.head_eq]
    simp [stage]

theorem gate_eq (a : z.net.Label) (i : Fin z.m) (b : Bool) :
    Strips.Tiles.act (Strips.order z.L) (z.D.p i) (portAt b true a.1)
      (portAt b false a.1) (z.x a.1) a.2 = z.net.chooseGate i b a :=
  by
    suffices h : ∀ a : z.net.Label,
        Strips.Tiles.act (Strips.order z.L) (z.D.p i) (portAt b true a.1)
          (portAt b false a.1) (z.x a.1) a.2 = z.net.chooseGate i b a from h a
    have H (D : Scaled.Ledger z.x (fun j => (z.f j).zone) z.σ z.τ)
        (he : D = z.D) (a : D.Label) :
        Strips.Tiles.act (Strips.order z.L) (D.p i) (portAt b true a.1)
          (portAt b false a.1) (z.x a.1) a.2 = D.chooseGate i b a := by
      subst D
      have hh := z.ord
      change ordered z.L z.full z.D = z.D at hh
      revert a
      rw [← hh]
      intro a
      exact Ordered.chooseGate_eq z.L z.full z.D i b ((Ordered.label z.L z.full z.D).symm a)
    exact H z.D rfl

end Task

def takeGate (i : ℕ) (b : Bool) (a : Action) : Option ID :=
  if a = none then none
  else some (i,if b then (a.getD default).2 else (a.getD default).1)

theorem tap_eq (z : Task) (a : z.net.Label) (j : Fin z.stages) (b : Bool) :
    takeGate (z.stage j).val b
      (describe (z.net.chooseGate (z.stage j) (decide (z.m ≤ j.val)) a)) =
    atGate key (z.net.line.tap a j b) := by
  rw [Line.tap,z.stage_eq]
  cases z.net.chooseGate (z.stage j) (decide (z.m ≤ j.val)) a <;> cases b <;> rfl

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
    {i : ∀ t, Fin (z t).m} {a : ∀ t, (z t).net.Label} {j : ∀ t, Fin (z t).stages}
    {b : Ω → Bool}

theorem stage_time (h : Readable e z) (hj : Runs e (fun t => (j t).val)) :
    Runs e (fun t => ((z t).stage (j t)).val) := by
  apply ((hj.ltN h.count).branch ((h.count.subN (.const 1)).subN hj) (hj.subN h.count)).congr
  intro t
  unfold Task.stage
  split <;> simp
  omega

theorem gate_time (h : Readable e z) (hi : Runs e (fun t => (i t).val))
    (hb : Runs e b) (ha : Runs e (fun t => (z t).label (a t))) :
    Runs e (fun t => describe ((z t).net.chooseGate (i t) (b t) (a t))) := by
  let v := fun t => (a t).1
  have hp := (h.site (i := i) hi).snd.snd
  have hx := OptionTape.flow_time (i := fun t => (v t).1) (j := fun t => (v t).2)
    h.graph ha.fst.fst ha.fst.snd
  refine (tile_action (p := fun t => (z t).D.p (i t))
    (q := fun t => portAt (b t) true (v t)) (r := fun t => portAt (b t) false (v t))
    h.graph.fst h.order hp (portAt_time (v := v) hb ha.fst true)
    (portAt_time (v := v) hb ha.fst false) hx ha.snd).congr ?_
  exact fun _ => congrArg describe (Task.gate_eq _ _ _ _)

theorem tap_time (h : Readable e z) (ha : Runs e (fun t => (z t).label (a t)))
    (hj : Runs e (fun t => (j t).val)) (side : Bool) :
    Runs e (fun t => atGate key ((z t).net.line.tap (a t) (j t) side)) := by
  have hi := stage_time (j := j) h hj
  have g := gate_time (a := a) (i := fun t => (z t).stage (j t)) h hi (h.count.leN hj) ha
  have y := g.getD (.const default)
  have pick := ((Runs.const side).test.branch y.snd y.fst)
  exact ((g.equal (.const none)).branch (.const none)
    ((hi.pair pick).single.atIndex (.const 0))).congr (fun _ => tap_eq _ _ _ _)

end Region
end ATSP.Runtime.ReturnTime
