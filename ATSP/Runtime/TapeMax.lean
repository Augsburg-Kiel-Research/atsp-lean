/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeMachine

/-! # Constructing and solving the optimality LP on binary tapes

The objective vector determines the column count, even for an empty
constraint list. Primal rows are followed by nonnegativity of the dual,
the two inequalities for each dual equality and a value comparison.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2400000
@[expose] public section
namespace ATSP.Runtime.Tape
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Program := (ℕ × List ℚ) × Rational
def programEnc := encProd (encProd encUnary (encList encRat)) rationalEnc

def zeroes (l : List ℚ) := l.map fun _ => (0 : ℚ)

def nonpositive (n i : ℕ) :=
  (List.range n).map fun j => if j = i then (-1 : ℚ) else 0

def dualRows (p : Program) (neg : Bool) :=
  (List.range p.1.2.length).map fun j => zeroes p.1.2 ++
    p.2.1.map fun l => if neg then -(l.getD j 0) else l.getD j 0

def optimalRows (p : Program) :=
  (p.2.1.map fun l => l ++ zeroes p.2.2) ++
  ((List.range p.2.2.length).map (fun i => zeroes p.1.2 ++ nonpositive p.2.2.length i) ++
    (dualRows p false ++ (dualRows p true ++ [p.1.2.map Neg.neg ++ p.2.2])))

def optimalRhs (p : Program) :=
  p.2.2 ++ (zeroes p.2.2 ++ (p.1.2 ++ (p.1.2.map Neg.neg ++ [0])))

def optimalQuery (p : Program) : Query :=
  ((p.1.2.length + p.2.2.length,p.1.1),(optimalRows p,optimalRhs p))

def keepPrimal (q : ℕ × Response) : Response := (q.2.1,q.2.2.take q.1)

def maximize (p : Program) := keepPrimal (p.1.2.length,solve (optimalQuery p))

theorem rows_time :
    ComputableInPolyTime optimalRows programEnc (encList (encList encRat)) := by
  unfold programEnc rationalEnc
  polytime [optimalRows,dualRows,zeroes,nonpositive]

theorem rhs_time :
    ComputableInPolyTime optimalRhs programEnc (encList encRat) := by
  unfold programEnc rationalEnc
  polytime [optimalRhs,zeroes]

theorem optimalQuery_time : ComputableInPolyTime optimalQuery programEnc queryEnc := by
  have x := fst (encProd encUnary (encList encRat)) rationalEnc
  have a := snd (encProd encUnary (encList encRat)) rationalEnc
  have m := (length_list encRat).comp a.snd'
  have n := (length_list encRat).comp x.snd'
  exact ((unary_add' n m).prod x.fst').prod (rows_time.prod rhs_time)

theorem keepPrimal_time :
    ComputableInPolyTime keepPrimal (encProd encUnary responseEnc) responseEnc := by
  unfold responseEnc
  polytime [keepPrimal]

theorem maximize_time : ComputableInPolyTime maximize programEnc responseEnc := by
  have x := fst (encProd encUnary (encList encRat)) rationalEnc
  exact keepPrimal_time.comp (((length_list encRat).comp x.snd').prod
    (solve_time.comp optimalQuery_time))

end ATSP.Runtime.Tape
