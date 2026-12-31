/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactMatrix
public import ATSP.Runtime.BoxOrder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-! # Four unary coordinates for compact LP indices

The first coordinate identifies the summand. A two-index summand uses
the last two coordinates, and a single vertex uses only the last one.
-/

@[expose] public section
namespace ATSP.Runtime.Flat
open Turing.MultiTapeTM

abbrev Key := ℕ × ℕ × ℕ × ℕ

abbrev keyEnc := encProd encUnary (encProd encUnary (encProd encUnary encUnary))

variable {n : ℕ}

def col : Compact.Col (Fin n) → Key
  | .inl (i,j) => (0,0,i.val,j.val)
  | .inr (.inl (i,j)) => (1,0,i.val,j.val)
  | .inr (.inr (.inl (t,i,j))) => (2,t.val,i.val,j.val)
  | .inr (.inr (.inr (.inl (t,i,j)))) => (3,t.val,i.val,j.val)
  | .inr (.inr (.inr (.inr (i,j)))) => (4,0,i.val,j.val)

def row : Compact.Row (Fin n) → Key
  | .inl i => (0,0,0,i.val)
  | .inr (.inl (i,j)) => (1,0,i.val,j.val)
  | .inr (.inr (.inl (i,j))) => (2,0,i.val,j.val)
  | .inr (.inr (.inr (.inl (t,i,j)))) => (3,t.val,i.val,j.val)
  | .inr (.inr (.inr (.inr (t,i)))) => (4,0,t.val,i.val)

end ATSP.Runtime.Flat
