/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegionCuts
public import ATSP.Machine.Argmax

/-! # Regional solver. Exact capacities of all split wires, including fractional and zero mass -/

set_option synthInstance.maxSize 24576
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Prices Scaled Deletion
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices HasOrder)

namespace Region

open Network.Portions EulerStack

private theorem prev_eq (l : List ℚ) (t : ℚ) :
    let a := 0 :: l.filter (fun x => decide (x < t))
    ((a.argmax id).map id).getD 0 = prev l.toFinset t := by
  intro a
  have ha (x : ℚ) : x ∈ a ↔ x ∈ lower l.toFinset t := by simp [lower,a]
  cases he : a.argmax id with
  | none => exact absurd (List.argmax_eq_none.mp he) (List.cons_ne_nil _ _)
  | some i =>
    have hi : i ∈ a.argmax id := he
    change i = (lower _ _).max' _
    refine le_antisymm (Finset.le_max' _ _ ((ha i).mp (List.argmax_mem hi))) ?_
    apply Finset.max'_le
    exact fun j hj => List.le_of_mem_argmax ((ha j).mpr hj) hi

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
    {a : ∀ t, (z t).net.Label} {d : Ω → ℚ}

theorem prev_time (h : Readable e z) (hd : Runs e d) :
    Runs e (fun t => prev (z t).net.positions (d t)) := by
  have xs := (Runs.const 0).cons ((positions_time h).keep
    (fun t x => decide (x < d t)) (Runs.slot.lt hd.capture))
  apply ((xs.records.maxRecord (fun _ => id) Runs.slot).getD (.const 0)).congr
  intro t
  exact (prev_eq _ _).trans (congrArg (fun s => prev s (d t)) (Return.boundaries (z t).ord))

theorem amount_time (h : Readable e z) (ha : Runs e (fun t => (z t).label (a t))) :
    Runs e (fun t => (z t).net.line.amount (a t)) := by
  have hx := OptionTape.flow_time (i := fun t => (a t).1.1) (j := fun t => (a t).1.2)
    h.graph ha.fst.fst ha.fst.snd
  exact h.scale.mul ((ha.snd.le hx).branch
    ((Runs.const 0).max (ha.snd.sub (prev_time h ha.snd))) (.const 0))

end Region
end ATSP.Runtime.ReturnTime
