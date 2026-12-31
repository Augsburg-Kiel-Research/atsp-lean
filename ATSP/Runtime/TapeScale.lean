/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoundScale
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! # The binary tape interface for denominator clearing

The common multiplier includes every denominator of every row and
the right hand side. These maps are total on lists, including empty
or ragged matrices.
-/

@[expose] public section
namespace ATSP.Runtime.Tape
open Turing.MultiTapeTM

abbrev Rational := List (List ℚ) × List ℚ
abbrev Integer := List (List ℤ) × List ℤ

def rationalEnc := encProd (encList (encList encRat)) (encList encRat)
def integerEnc := encProd (encList (encList encIntBin)) (encList encIntBin)

def denominator (row : List ℚ) := (row.map Rat.den).prod

def multiplier (x : Rational) := (x.1.map denominator).prod * denominator x.2

def clear (x : Rational) : Integer :=
  let D := multiplier x
  (x.1.map (List.map (Bound.scaled D)),x.2.map (Bound.scaled D))

end ATSP.Runtime.Tape
