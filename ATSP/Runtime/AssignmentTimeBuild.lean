/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeEncode
public import ATSP.Runtime.TapeScaleTime
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination

/-! # Constructing and executing an entire subdivided network

An arc contains the tail and head numbers, lower bound, residual
capacity, and unscaled toll. The machine subtracts lower bounds
in the balance equations and clears all cost denominators. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.FlowTape
open ATSP.Machine Turing.MultiTapeTM

abbrev Arc := ℕ × ℕ × ℚ × ℚ × ℚ
abbrev Input := ℕ × List Arc

def arc (d : Input) (i : ℕ) : Arc := d.2[i - d.1]?.getD (0,0,0,0,0)
def scale (d : Input) := Tape.denominator (d.2.map fun a => a.2.2.2.2)

def cap (d : Input) (i j : ℕ) :=
  if i < d.1 ∧ d.1 ≤ j ∧ (arc d j).1 = i then (arc d j).2.2.2.1
  else if j < d.1 ∧ d.1 ≤ i ∧ (arc d i).2.1 = j then (arc d i).2.2.2.1 else 0

def cost (d : Input) (i j : ℕ) :=
  if i < d.1 ∧ d.1 ≤ j then (scale d : ℚ) * (arc d j).2.2.2.2 else 0

def balance (d : Input) (i : ℕ) :=
  if i < d.1 then
    (d.2.map (fun a => if a.2.1 = i then a.2.2.1 else 0)).sum -
    (d.2.map (fun a => if a.1 = i then a.2.2.1 else 0)).sum
  else 0

def build (d : Input) := dense (d.1 + d.2.length) (cap d) (cost d) (balance d)
def run (d : Input) := (build d).answerWords.map (fun i : ℕ => (i : ℚ))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {d : Ω → Input} {i j : Ω → ℕ}

theorem arc_time (hd : Runs e d) (hi : Runs e i) :
    Runs e (fun x => arc (d x) (i x)) :=
  (hd.snd.atIndex (hi.subN hd.fst)).getD (.const _)

theorem scale_time (hd : Runs e d) : Runs e (fun x => (scale (d x) : ℚ)) := by
  have t := hd.snd.select (fun _ a => a.2.2.2.2) Runs.slot.snd.snd.snd.snd
  apply (t.call (ComputableInPolyTime.rat_natCast.comp
    Cslib.LinearAlgebra.rowDenomProd_computableInPolyTime)).congr
  intro x
  simp only [Function.comp_apply,scale,Tape.denominator,Cslib.LinearAlgebra.rowDenomProd,
    List.prod_eq_foldl,List.foldl_map]

theorem cap_time (hd : Runs e d) (hi : Runs e i) (hj : Runs e j) :
    Runs e (fun x => cap (d x) (i x) (j x)) := by
  have a := arc_time hd hi
  have b := arc_time hd hj
  exact ((hi.ltN hd.fst).conj ((hd.fst.leN hj).conj (b.fst.equal hi))).branch b.snd.snd.snd.fst
    (((hj.ltN hd.fst).conj ((hd.fst.leN hi).conj (a.snd.fst.equal hj))).branch a.snd.snd.snd.fst
      (.const 0))

theorem cost_time (hd : Runs e d) (hi : Runs e i) (hj : Runs e j) :
    Runs e (fun x => cost (d x) (i x) (j x)) :=
  ((hi.ltN hd.fst).conj (hd.fst.leN hj)).branch
    ((scale_time hd).mul (arc_time hd hj).snd.snd.snd.snd) (.const 0)

theorem balance_time (hd : Runs e d) (hi : Runs e i) :
    Runs e (fun x => balance (d x) (i x)) :=
  (hi.ltN hd.fst).branch
    ((hd.snd.select (fun x a => if a.2.1 = i x then a.2.2.1 else 0)
      ((Runs.slot.snd.fst.equal hi.capture).branch Runs.slot.snd.snd.fst (.const 0))).sum.sub
    (hd.snd.select (fun x a => if a.1 = i x then a.2.2.1 else 0)
      ((Runs.slot.fst.equal hi.capture).branch Runs.slot.snd.snd.fst (.const 0))).sum) (.const 0)

theorem build_time :
    ComputableInPolyTime build code
      Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.encCostFlowInstance := by
  have h := Runs.input (id (α := Input))
  have n := h.fst.plus h.snd.count
  let l := fun x : Input => List.range (x.1 + x.2.length)
  have t : Runs (read l id (fun _ z => z)) (fun u => l u.w) := n.range.capture
  refine dense_time (a := cap) (c := cost) (b := balance) n ?_ ?_ ?_
  · exact n.range.selectMany (fun x i => (List.range (x.1 + x.2.length)).map (cap x i))
      (t.select (fun u => cap u.w u.item)
        (cap_time h.capture.capture Runs.slot.capture .slot))
  · exact n.range.selectMany (fun x i => (List.range (x.1 + x.2.length)).map (cost x i))
      (t.select (fun u => cost u.w u.item)
        (cost_time h.capture.capture Runs.slot.capture .slot))
  · exact n.range.select balance (balance_time h.capture .slot)

theorem run_time (hd : Runs e d) : Runs e (fun x => run (d x)) :=
  by
    have ht : ComputableInPolyTime run code code := by
      unfold run
      exact ((ComputableInPolyTime.map ComputableInPolyTime.rat_natCast).comp
        (Flow.solver_poly.comp build_time))
    exact hd.call ht

end ATSP.Runtime.FlowTape
