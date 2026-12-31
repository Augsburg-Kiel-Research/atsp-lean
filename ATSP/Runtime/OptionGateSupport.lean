/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateData

/-! # Subdivided graphs. Exact support tests in all three modes -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open GateTape (items Catalog product table read_table lookup both)
open OptionTape (V vertex val_vector HasGraph HasVertices flow_time vertices)
open ATSP.Machine BoxLP Local OfferLP Scaled

open GateTape (fixed outside common allow permitted stock)

variable {m : ℕ}

theorem outside_eq (g : G (V m)) : outside (gid g) = true ↔ exterior g := by
  rcases g with (_|(_|_))|⟨p,q⟩ <;> simp [outside,exterior,gid,fixed,pid]

theorem common_eq (empty a : Bool) (q : Port (V m)) (g : G (V m)) :
    common empty a (pid q) (gid g) = true ↔ Input.common empty a q g := by
  rcases g with (_|(_|_))|⟨p,r⟩ <;> cases a <;>
    simp [Input.common,GateTape.common,gid,fixed,pid_inj.eq_iff]

theorem allow_eq (b : Mode (V m)) (a : Bool) (q : Port (V m)) (g : G (V m)) :
    allow (mode b) a (pid q) (gid g) = true ↔ b.permit a q g := by
  have he : gid g = (none,none) ↔ g = core (V m) :=
    show gid g = gid (core (V m)) ↔ _ from gid_inj.eq_iff
  cases b <;> cases a <;>
    simp only [allow,mode,Mode.permit,Bool.false_eq_true,ite_true,ite_false,
      Bool.and_eq_true,decide_eq_true_eq,he,outside_eq,and_assoc] <;> simp [pid]

theorem permitted_eq (z : Input (V m)) (j : Col (V m)) :
    permitted (record z) (col j) = true ↔ z.allowed j := by
  simp only [permitted,record,col,Bool.and_eq_true,common_eq,allow_eq,Input.allowed]

theorem stock_eq (b : Mode (V m)) (j : Col (V m)) :
    stock (mode b) (col j) = OfferLP.stock b j := by
  cases b <;> simp [GateTape.stock,mode,col,pid,OfferLP.stock]

end ATSP.Runtime.OptionGate
