/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxReduce
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Constructing the radius and decoding the signed LP answer on binary tapes

The first coordinate is the common positive normalization. The next
two blocks are the positive and negative variables in the same order.
Use the dimensions and coefficient width as unary counters. The radius
itself and all rational numbers are encoded in binary.
-/

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Tape
open Turing.MultiTapeTM ComputableInPolyTime

def rad (m n k : ℕ) := (2 : ℕ) ^ BoxLP.width m n k

theorem rad_time {α : Type} {e : α ↪ List Bool} {m n k : α → ℕ}
    (hm : ComputableInPolyTime m e encUnary)
    (hn : ComputableInPolyTime n e encUnary)
    (hk : ComputableInPolyTime k e encUnary) :
    ComputableInPolyTime (fun x => rad (m x) (n x) (k x)) e encNat := by
  have hd := unary_add' (unary_mul' (const 2) hn) hm
  have hs := unary_add' hk (unary_mul' hk (unary_add' (unary_mul' hm hn) hm))
  have hl := unary_add' (unary_mul' hd hd)
    (unary_mul' (unary_add' (unary_add' hm (unary_mul' (unary_add' hs (const 1)) (const 2)))
      (const 1)) hd)
  exact binary_two_pow.comp (unary_add' hs hl)

abbrev Response := Bool × List ℚ
def responseEnc := encProd encBool (encList encRat)

def value (n : ℕ) (xs : List ℚ) (j : ℕ) : ℚ :=
  (xs.getD (j+1) 0 - xs.getD (n+j+1) 0) / xs.getD 0 0

def decode (q : ℕ × Response) : Response :=
  (q.2.1, if q.2.1 then (List.range q.1).map (value q.1 q.2.2) else [])

theorem decode_time :
    ComputableInPolyTime decode (encProd encUnary responseEnc) responseEnc := by
  have n := fst encUnary (encProd encBool (encList encRat))
  have a := snd encUnary (encProd encBool (encList encRat))
  have u := fst (encProd encUnary (encProd encBool (encList encRat))) encUnary
  have j := snd (encProd encUnary (encProd encBool (encList encRat))) encUnary
  have x := a.snd'.comp u
  have left := listGetDWithInput x (unary_add' j (const 1)) 0
  have right := listGetDWithInput x (unary_add' (unary_add' (n.comp u) j) (const 1)) 0
  have t := listGetDWithInput x (const 0) 0
  have table := mapWithInput (f := fun q : ℕ × Response => value q.1 q.2.2) (range.comp n) (rat_div' (rat_sub' left right) t)
  exact a.fst'.prod (a.fst'.ite table (const []))

end ATSP.Runtime.Tape
