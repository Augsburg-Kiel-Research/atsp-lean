/- SPDX-License-Identifier: Apache-2.0 -/
module

import Solution

open ATSP

-- Both endpoints repeat. A zero-length internal list is valid for a singleton tour.
example : shortcut 1 4 [1,2,4,3,2,1,4] = [3,2] := by decide +kernel
example : shortcut 0 0 [0,0] = ([] : List Nat) := by decide +kernel
example : shortcut 0 0 [1,0,2,2,0] = [1,2] := by decide +kernel

-- Closing adds to an existing reverse arc. The original amount is retained.
example : closePath (0 : Fin 2) 1 (fun _ => 1/2) (1,0) = 3/2 := by decide +kernel

-- A directed triangle need not have symmetric costs.
def triangle : DirectedMetric (Fin 3) where
  cost i j := if i = j then 0 else if j = i + 1 then 1 else 2
  nonneg := by decide +kernel
  diag := by decide +kernel
  triangle := by decide +kernel

example : triangle.cost 0 1 ≠ triangle.cost 1 0 := by decide +kernel
example : Cslib.Algorithms.Lean.TSP.walkCost triangle.cost 0 [1,2] 0 = 3 := by decide +kernel

-- Two parallel wires share one compulsory return. A fractional witness is
-- allowed even when the two wires have different, signed costs.
private def wires (j : Fin 3) : Fin 2 × Fin 2 := if j = 2 then (1,0) else (0,1)
private def lower (j : Fin 3) : ℤ := if j = 2 then 1 else 0
private def fractions (j : Fin 3) : ℚ := if j = 2 then 1 else 1/2
private def charges (j : Fin 3) : ℚ := if j = 0 then -3 else 1

example : ∃ z : Fin 3 → ℤ, Network.Feasible wires lower (fun _ => 1) (fun j => (z j : ℚ)) ∧
    charges ⬝ᵥ (fun j => (z j : ℚ)) ≤ charges ⬝ᵥ fractions := by
  apply Network.round
  unfold Network.Feasible Cslib.Matrix.TotalUnimodularity.inRatBoxPolyhedron
  decide +kernel

-- The two rows force x ≤ 1/3 and x ≥ 1/2.
example : ¬ ∃ x : Unit → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    ∀ i : Bool, (if i then -1/3 else 1/2 : ℚ) +
      (∑ j, (if i then 1 else -1 : ℚ) * x j) ≤ 0 := by
  apply Certificate.infeasible (a := fun (i : Bool) (_ : Unit) => if i then 1 else -1)
    (b := fun i => if i then -1/3 else 1/2) (w := fun _ => 1)
  · decide +kernel
  · decide +kernel
#print axioms ATSP.Deletion.scale_two_tour
#print axioms ATSP.Path.Rooted.scale_two_path

-- Structural orders for the rational feasibility matrices.
example : (Runtime.BoxLP.standard.order (Option Bool)).items = [none,some false,some true] :=
  by decide +kernel
example : (Runtime.BoxLP.standard.order (Bool × Fin 2)).items =
    [(false,0),(false,1),(true,0),(true,1)] := by decide +kernel
example : (Runtime.BoxLP.standard.order (Unit ⊕ Fin 2)).items =
    [.inl (),.inr 0,.inr 1] := by decide +kernel

-- Restriction keeps the input order, including for nonconsecutive indices.
example :
    (Runtime.restrictOrder [2,0,1] ({1,2} : Finset (Fin 3))).map Subtype.val = [2,1] :=
  by decide +kernel

-- The cost statements refer to specific output lists for a numbered input.
example : Cover.Guarantee triangle 0 (Runtime.numberedTour triangle 0) (5664071/1000000) :=
  Runtime.numberedTour_spec triangle 0
example : Reduction.Guarantee triangle 0 2 (5664071/1000000+1/100)
    (Runtime.numberedPath triangle 0 2 (1/100)) :=
  Runtime.numberedPath_spec triangle (by decide +kernel) (by decide +kernel)

#print axioms Runtime.numberedTour_spec
#print axioms Runtime.numberedPath_spec

-- The homogeneous coordinate is followed by two blocks of equal size
-- and arbitrary trailing slacks. Verify signed output and failure.
example : Runtime.Tape.decode (2,true,[2,4,0,1,7,30]) = (true,[3/2,-7/2]) :=
  by decide +kernel
example : Runtime.Tape.decode (2,false,[]) = (false,[]) := by decide +kernel
example : Runtime.Tape.decode (0,true,[1]) = (true,[]) := by decide +kernel
example : Runtime.Tape.clear ([[1/2,-1/3]],[1/5]) = ([[15,-10]],[6]) :=
  by decide +kernel

#print axioms Runtime.Tape.binary_solver


-- The optimizer forms both sides of the dual equality, then drops
-- the dual part of the solution in the same variable order.
example : Runtime.Tape.optimalQuery ((4,[3]),([[2]],[7])) =
    ((2,4),([[2,0],[0,-1],[0,2],[0,-2],[-3,7]],[7,0,3,-3,0])) :=
  by decide +kernel
example : Runtime.Tape.keepPrimal (1,true,[-2,5]) = (true,[-2]) := by decide +kernel

#print axioms Runtime.Tape.binary_optimizer

-- The finite routine selects the assignment branch for this input.
example : Cover.Guarantee triangle 0 (Runtime.finiteTour triangle 0) (Cover.coefficient 3) :=
  Runtime.finiteTour_spec triangle 0 (by decide)
example : Runtime.finiteTour triangle 0 =
    Runtime.logarithmicTour (fun i => List.mem_finRange i) triangle 0 := by
  simp [Runtime.finiteTour]

#print axioms Runtime.finiteTour_spec
#print axioms Runtime.MetricTape.output_le

-- Initial rows have the correct signs, including the case of equal terminals.
example : (Runtime.Flat.amounts (Runtime.Flat.flat triangle 0 2)).take 3 = [1,0,-1] :=
  by decide +kernel
example : (Runtime.Flat.amounts (Runtime.Flat.flat triangle 1 1)).take 3 = [0,0,0] :=
  by decide +kernel
example : (Runtime.Flat.objectives (Runtime.Flat.flat triangle 0 2)).take 9 =
    [0,-1,-2,-2,0,-1,-1,-2,0] := by decide +kernel

-- One assignment cycle may contain both slots. Each route stops at the next slot.
private def cycle : Runtime.Twins.Node Bool → Runtime.Twins.Node Bool
  | .inl i => .inr (decide (i = 1))
  | .inr false => .inl 1
  | .inr true => .inl 0

example : Runtime.Twins.decode cycle 0 = [false] := by decide +kernel
example : Runtime.Twins.decode cycle 1 = [true] := by decide +kernel

#print axioms Runtime.Flat.binary_primal
#print axioms Runtime.PathPack.run_spec

#print axioms RealLP.finite_tour_spec
#print axioms RealLP.joint_bound
#print axioms RealLP.binary_optimum

-- The independent encoding definitions agree with the machine on all inputs.
example (a : ℚ) : Palomar.rationalBits a = Turing.MultiTapeTM.encRat a := rfl
example {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n) :
    Palomar.inputBits c s t = Runtime.MetricTape.path c s t := rfl
example {n : ℕ} (l : List (Fin n)) :
    Palomar.outputBits l = Runtime.MetricTape.answer l := rfl

#print axioms Palomar.binaryTour
#print axioms Palomar.binaryPath
#print axioms Palomar.binarySharp
#print axioms Runtime.PlanTime.binary_path
#print axioms Runtime.ReturnTime.binary_path
