/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeData

/-! # Exact support tests in all three modes -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine BoxLP Local OfferLP Scaled

def fixed (g : K) := g.2.getD default

def outside (g : K) :=
  if g.2 = none then decide (g.1 = some true)
  else (fixed g).1.1 && (fixed g).1.2.1

def common (empty a : Bool) (p : P) (g : K) :=
  if g.2 = none then
    if g.1 = none then true else decide (g.1 = some true ∧ (empty = true → a = false))
  else decide (p = if a then (fixed g).1 else (fixed g).2)

def allow (b : Branch) (a : Bool) (p : P) (g : K) :=
  let center : K := (none,none)
  if b.1 = 1 then
    decide ((p.1 = b.2.1 → p.2.1 = false → g = center) ∧
      (b.2.2.2.1 = a → g = center → p.1 = a)) &&
    (if a then decide ((p.1 = true ∧ p.2.1 = true) ↔ outside g = true)
      else decide (outside g = true → p.1 = false ∧ p.2.1 = true))
  else decide (a = true → g = center ∧ p.1 = b.2.1 ∧ p.2.1 = decide (b.1 = 0))

def permitted (d : Record) (j : J) :=
  common d.2.2.2.2.2.2.2 j.1 j.2.1 j.2.2 && allow d.2.2.2.1 j.1 j.2.1 j.2.2

def stock (b : Branch) (j : J) : ℚ :=
  if b.1 = 1 ∧ j.1 = true ∧ j.2.1.1 = b.2.1 ∧ j.2.1.2.1 = true then 1 else 0

variable {m : ℕ}

theorem outside_eq (g : G (Fin m)) : outside (gid g) = true ↔ exterior g := by
  rcases g with (_|(_|_))|⟨p,q⟩ <;> simp [outside,exterior,gid,fixed,pid]

theorem common_eq (empty a : Bool) (q : Port (Fin m)) (g : G (Fin m)) :
    common empty a (pid q) (gid g) = true ↔ Input.common empty a q g := by
  rcases g with (_|(_|_))|⟨p,r⟩ <;> cases a <;>
    simp [Input.common,common,gid,fixed,pid_inj.eq_iff]

theorem allow_eq (b : Mode (Fin m)) (a : Bool) (q : Port (Fin m)) (g : G (Fin m)) :
    allow (mode b) a (pid q) (gid g) = true ↔ b.permit a q g := by
  have he : gid g = (none,none) ↔ g = core (Fin m) :=
    show gid g = gid (core (Fin m)) ↔ _ from gid_inj.eq_iff
  cases b <;> cases a <;>
    simp only [allow,mode,Mode.permit,Bool.false_eq_true,ite_true,ite_false,
      Bool.and_eq_true,decide_eq_true_eq,he,outside_eq,and_assoc] <;> simp [pid]

theorem permitted_eq (z : Input (Fin m)) (j : Col (Fin m)) :
    permitted (record z) (col j) = true ↔ z.allowed j := by
  simp only [permitted,record,col,Bool.and_eq_true,common_eq,allow_eq,Input.allowed]

theorem stock_eq (b : Mode (Fin m)) (j : Col (Fin m)) :
    stock (mode b) (col j) = OfferLP.stock b j := by
  cases b <;> simp [stock,mode,col,pid,OfferLP.stock]

end ATSP.Runtime.GateTape
