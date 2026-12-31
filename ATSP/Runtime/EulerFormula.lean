/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionEntry
public import ATSP.Machine.RuntimeMenu

/-! # Evaluation of the finite rational gate formulas -/

@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine ATSP.Certificate.Tour ATSP.Certificate.Tour.Table

variable {Ω : Type} {R : Type} [ATSP.Machine.Code R] {e : Ω → R}
    {z : Ω → ℕ → ℚ} {i j : Ω → Profile} {p : Ω → ℚ}

abbrev HasProfile (e : Ω → R) (i : Ω → Profile) :=
  ∀ k, Runs e (fun t => (i t).data k)

theorem expression_time (hz : ∀ k, Runs e (fun t => z t k)) (a : Expr) :
    Runs e (fun t => a.eval (z t)) := by
  induction a with
  | var k => exact hz k
  | add u v hu hv => exact hu.add hv
  | scale k u hu => exact (Runs.const (k : ℚ)).mul hu

theorem arm_time (hi : HasProfile e i) (hj : HasProfile e j) (r : ArmChoice) :
    Runs e (fun t => armAt (i t) (j t) r) := by
  cases r
  · exact hi 4
  · exact hj 6
  · exact (hi 11).add (hj 12)

theorem x_time (hz : ∀ k, Runs e (fun t => z t k)) (hi : HasProfile e i)
    (hj : HasProfile e j) (k : Table.Code) :
    Runs e (fun t => xAt (z t) (i t) (j t) k) := by
  have a := expression_time hz D1
  have b := expression_time hz D2
  have c := (hi 7).add (hj 9)
  cases k with
  | P | Q | v | w => exact a.add b
  | r => exact (a.add (hj 10)).add (expression_time hz t.b)
  | s => exact (a.add (hi 8)).add (expression_time hz u.a)
  | h => exact (a.add (hj 10)).add (expression_time hz Vz)
  | b => exact (a.add (hi 8)).add (expression_time hz Vw)
  | m => exact c.add b
  | a => exact c.add (expression_time hz Vs)
  | c => exact c.add (expression_time hz Vw)

theorem y_time (hi : HasProfile e i) (hj : HasProfile e j) (k : Table.Code) :
    Runs e (fun t => yAt (i t) (j t) k) := by
  cases k with
  | P | r => exact hi 4
  | Q | s => exact hj 5
  | v => exact (hi 11).add (hj 12)
  | w => exact (hi 13).add (hj 14)
  | h => exact hi 11
  | b => exact hj 14
  | m | a | c => exact .const 0

theorem z_time (hi : HasProfile e i) (hj : HasProfile e j) (k : Table.Code) :
    Runs e (fun t => zAt (i t) (j t) k) := by
  cases k with
  | h => exact hj 12
  | b => exact hi 13
  | _ => exact .const 0

theorem score_time (s : Scales.Row) (hz : ∀ k, Runs e (fun t => z t k))
    (hi : HasProfile e i) (hj : HasProfile e j) (r : ArmChoice) (k : Table.Code)
    (hp : Runs e p) : Runs e (fun t => scoreAt s (z t) (i t) (j t) r k (p t)) := by
  have a := (arm_time hi hj r).add (hp.mul (x_time hz hi hj k))
  have b := a.add ((Runs.const (rate s.a)).mul (y_time hi hj k))
  have c := b.add ((Runs.const (rate s.a - rate s.l)).mul (z_time hi hj k))
  have d := c.add ((Runs.const (1 - rate s.b)).mul ((hi 8).add (hj 9)))
  exact ((hi 0).add (hj 1)).add (d.div (.const 2))

end ATSP.Runtime.Decision
