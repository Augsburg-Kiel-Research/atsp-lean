/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatCost
public import ATSP.Runtime.FlatInput
public import ATSP.Runtime.FlatIndexLists
public import ATSP.Runtime.FlatMatrix

/-! # Constructing the capped LP from a flat table

Each equality contributes two opposite rows. Each column receives a
nonnegativity constraint, and the original arcs also get a cap.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1600000
@[expose] public section
namespace ATSP.Runtime.Flat
open Turing.MultiTapeTM ComputableInPolyTime

def coefficients (a : Instance) (i : Key) :=
  (cols a.1.1).map (coeff a.1.2.1 a.1.2.2 i)

def equations (a : Instance) := (rows a.1.1).map (coefficients a)

def amounts (a : Instance) := (rows a.1.1).map (right a.1.2.1 a.1.2.2)

def objectives (a : Instance) := (cols a.1.1).map (cost a.1.1 a.2)

def unit (i j : Key) : ℚ := if j = i then 1 else 0

def units (n : ℕ) (l : List Key) := l.map fun i => (cols n).map (unit i)

def build (a : Instance) : Tape.Program :=
  let n := a.1.1
  let m := equations a
  let b := amounts a
  let nonneg := units n (cols n)
  let capped := units n (arcs n)
  ((Bound.Capped.width n (width a.2),objectives a),
    ((m ++ (m.map (·.map Neg.neg) ++ nonneg.map (·.map Neg.neg))) ++ capped,
      (b ++ (b.map Neg.neg ++ (cols n).map fun _ => 0)) ++
        (arcs n).map fun _ => (Capacity.cap n : ℚ)))

end ATSP.Runtime.Flat
