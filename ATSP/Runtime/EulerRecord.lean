/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerSparse
public import ATSP.Runtime.EulerContactTime
public import ATSP.Runtime.EulerAttach
public import ATSP.Runtime.EulerOutput

/-!
# From a rounded circuit to a tour

The wire records carry two optional gate names, flow, physical endpoints
and a flag for crossing the central layer. The gate records carry a name
and flow, the associated region and compulsory walk, and the two possible
host names with the tariff flag and flow through the swing gate.

The computation reconstructs endpoints and all shortest walks from these
records, the primal vector and the sparse price list. The last phase
expands arc copies, traverses them and shortcuts the resulting walk.
-/

@[expose] public section
namespace ATSP.Runtime.EulerRecord
open EulerPaths EulerStack

abbrev Wire (J : Type) := ((Option J × Option J) × ℚ) × (ℕ × ℕ) × Bool
abbrev Plan := List ℕ × ℕ × ℕ × List ℕ
abbrev Host (J : Type) := (J × J) × Bool × ℚ
abbrev Gate (J : Type) := (J × ℚ) × Plan × Host J
abbrev NetworkData := (ℕ × List ℕ) × List ℚ × Pricing.Ledger
abbrev Seed := ℕ × ℕ × List ℕ
abbrev Data (J : Type) := NetworkData × Seed × List (Wire J) × List (Gate J)

variable {J : Type}

def into (w : Wire J) : WireEnd J ℕ := (w.1.1.2,w.1.2,w.2.1.2)

def out (w : Wire J) : WireEnd J ℕ := (w.1.1.1,w.1.2,w.2.1.1)

def plain (w : Wire J) : Row ℕ := (w.1.2,w.2.1.1,if w.2.2 then [w.2.1.2] else [])

def selectHost (h : Host J) := if h.2.1 && decide (h.2.2 ≠ 0) then h.1.1 else h.1.2

variable [DecidableEq J]

def render (ctx : NetworkData) (r : ℕ) (ins outs : List (WireEnd J ℕ)) (g : Gate J) : Row ℕ :=
  let n := ctx.1.1
  let i := endpoint r g.1.1 ins
  let j := endpoint r g.1.1 outs
  let h := g.2.1
  (g.1.2,i,link ctx.1.2 (grid n (Pricing.val n ctx.2.1)) h.1
    (grid n (Pricing.tollAt ctx.2.2)) n h.2.1 h.2.2.1 h.2.2.2 i j
    (decide (g.1.1 = selectHost g.2.2)))

def assemble (ctx : NetworkData) (s : Seed) (ws : List (Wire J)) (gs : List (Gate J)) :
    Input ℕ :=
  (ctx.1.2,s.1,s.1,s.2.1,s.2.2,
    ws.map plain ++ gs.map (render ctx s.1 (ws.map into) (ws.map out)))

def finish (p : Data J) := execute (assemble p.1 p.2.1 p.2.2.1 p.2.2.2)

end ATSP.Runtime.EulerRecord
