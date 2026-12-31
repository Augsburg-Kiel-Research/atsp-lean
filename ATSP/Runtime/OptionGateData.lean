/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateKeys
public import ATSP.Runtime.GateTimeTests

/-! # Subdivided graphs. The gate feasibility input
The record supplies capacities, scalars and tariffs. A mode specifies
either the high or low branch or a table of upper bounds. The table
is read only for stopped branches. No constraint matrix is supplied. -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine BoxLP Local OfferLP Scaled

open GateTape (Rates Branch Record quote lower upper)

variable {m : ℕ}

def rates (a : Tariff (V m)) : Rates :=
  (table side (Function.uncurry a.enter),table side (Function.uncurry a.leave),
    table gid a.central,a.move,a.transfer)

def mode : Mode (V m) → Branch
  | .high b => (0,b,0,false,[])
  | .low b d front => (1,b,d,front,[])
  | .stopped b u => (2,b,0,false,table pid u)

def record (z : Input (V m)) : Record :=
  (m,table pid z.cap,rates z.a,mode z.mode,z.τ,z.σ,z.budget,z.empty)

theorem quote_eq (z : Input (V m)) (j : Col (V m)) :
    quote (record z) (col j) = bill z j := by
  let t := (j.2.1.2.2.2,j.2.2)
  have he : ((pid j.2.1).2.2.2,gid j.2.2) = side t := rfl
  simp only [quote,record,col,rates,he,read_table side side_inj,read_table gid gid_inj,
    Option.getD_some]
  rfl

theorem lower_eq (cap : Port (V m) → ℚ) (b : Mode (V m)) (p : Port (V m)) :
    lower (table pid cap) (mode b) (pid p) = b.lower cap p := by
  cases b <;> simp [lower,mode,Mode.lower,read_table pid pid_inj]; rfl

theorem upper_eq (cap : Port (V m) → ℚ) (b : Mode (V m)) (p : Port (V m)) :
    upper (table pid cap) (mode b) (pid p) = b.upper cap p := by
  cases b <;> simp [upper,mode,Mode.upper,read_table pid pid_inj]

end ATSP.Runtime.OptionGate
