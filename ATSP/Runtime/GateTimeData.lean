/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeKeys

/-! # The gate feasibility input
The record supplies capacities, scalars and tariffs. A mode specifies
either the high or low branch or a table of upper bounds. The table
is read only for stopped branches. No constraint matrix is supplied. -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine BoxLP Local OfferLP Scaled

abbrev Caps := List (P × ℚ)
abbrev Rates := List (Side × ℚ) × List (Side × ℚ) × List (K × ℚ) × Bool × ℚ
abbrev Branch := ℕ × Bool × ℚ × Bool × Caps
abbrev Record := ℕ × Caps × Rates × Branch × ℚ × ℚ × ℚ × Bool

variable {m : ℕ}

def rates (a : Tariff (Fin m)) : Rates :=
  (table side (Function.uncurry a.enter),table side (Function.uncurry a.leave),
    table gid a.central,a.move,a.transfer)

def mode : Mode (Fin m) → Branch
  | .high b => (0,b,0,false,[])
  | .low b d front => (1,b,d,front,[])
  | .stopped b u => (2,b,0,false,table pid u)

def record (z : Input (Fin m)) : Record :=
  (m,table pid z.cap,rates z.a,mode z.mode,z.τ,z.σ,z.budget,z.empty)

def quote (d : Record) (j : J) : ℚ :=
  let a := d.2.2.1
  let s := d.2.2.2.2.2.1
  let t := (j.2.1.2.2.2,j.2.2)
  if j.1 then s * (a.1.lookup t).getD 0 + (a.2.2.1.lookup j.2.2).getD 0 * s
  else s * (a.2.1.lookup t).getD 0

def lower (c : Caps) (b : Branch) (p : P) :=
  if b.1 = 1 ∧ p.1 = true ∧ p.2.1 = true then (c.lookup p).getD 0 else 0

def upper (c : Caps) (b : Branch) (p : P) :=
  let v := (c.lookup p).getD 0
  if b.1 = 2 then min v ((b.2.2.2.2.lookup p).getD 0) else v

theorem quote_eq (z : Input (Fin m)) (j : Col (Fin m)) :
    quote (record z) (col j) = bill z j := by
  let t := (j.2.1.2.2.2,j.2.2)
  have he : ((pid j.2.1).2.2.2,gid j.2.2) = side t := rfl
  simp only [quote,record,col,rates,he,read_table side side_inj,read_table gid gid_inj,
    Option.getD_some]
  rfl

theorem lower_eq (cap : Port (Fin m) → ℚ) (b : Mode (Fin m)) (p : Port (Fin m)) :
    lower (table pid cap) (mode b) (pid p) = b.lower cap p := by
  cases b <;> simp [lower,mode,Mode.lower,read_table pid pid_inj]; rfl

theorem upper_eq (cap : Port (Fin m) → ℚ) (b : Mode (Fin m)) (p : Port (Fin m)) :
    upper (table pid cap) (mode b) (pid p) = b.upper cap p := by
  cases b <;> simp [upper,mode,Mode.upper,read_table pid pid_inj]

end ATSP.Runtime.GateTape
