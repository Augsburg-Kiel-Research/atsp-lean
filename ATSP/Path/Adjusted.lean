/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ClipCharges
public import ATSP.Path.Marking
public import ATSP.Scaled.Observation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaled regional ledger with exposed stations

Opening a crossing arc separates the two costs of its incident gates.
The new graph emits their joint charge fractionally and records both
pieces independently on an integral solution.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion ATSP.Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

variable {σ τ : ℚ}

structure Adjusted (P : ReturnPlan hx R) (Y : Shore {s,t} → ℚ) (σ τ : ℚ) where
  o : Bool
  n : ℕ
  f : Fin n → Node (directed o hx) (prices x R Y)
  F : Control f (seed P)
  owner : Fin n → R
  inside : ∀ i, F.W i ⊆ embed (component x (owner i).val)
  D : Ledger (directed o hx) (fun i => (f i).zone) σ τ
  a : Fin n → Tariff (Option V)
  covers : ∀ i, (a i).Covers (D.p i) (f i)

namespace Adjusted
open Network.Portions Network.Stages
open scoped Classical

variable (B : Adjusted P Y σ τ)

abbrev A := B.D.Label
abbrev E := B.D.E
abbrev G := Key (Option V) B.n
abbrev U := Network.Stages.Place (Option V) B.A (B.n+B.n)
abbrev Z := Joint B.E B.G → ℚ
abbrev line := B.D.line
abbrev routing := B.D.gates
abbrev center := Layout.center B.n

def realArc (e : B.E) := orient B.o e.1.1

def opened (e : B.E) : Prop := e.2 = B.center ∧ outer x (B.realArc e)

def clip : Clip V B.routing where
  o := B.o
  cut e := decide (B.opened e)
  arc := B.realArc
  cost e := if e.2 = B.center ∧ ¬outer x (B.realArc e) then tollAt Y (B.realArc e) else 0
  gate := Ledger.centerCost B.a

theorem cut (e : B.E) : B.clip.cut e ↔ B.opened e := decide_eq_true_iff

theorem sum_all (w : Arc V → ℚ) :
    ∑ a : B.A, B.line.amount a * w (orient B.o a.1) =
      σ * ∑ e, subdivide s t x e * w e := by
  rw [← orient_equiv B.o (fun e => subdivide s t x e * w e),mul_sum]
  have h := aggregate B.D.zero B.F.feasible.nonneg B.D.full (fun e => w (orient B.o e)) σ
  exact h.trans (sum_congr rfl fun e _ => mul_assoc _ _ _)

theorem outside_sum (w : Arc V → ℚ) :
    (∑ e : B.E, if B.clip.cut e then B.routing.amount e * w (B.clip.arc e) else 0) =
      σ * ∑ e, weighted x s t w e := by
  rw [Fintype.sum_prod_type]
  have hw (a : B.A) :
      (∑ j, if B.clip.cut (a,j) then B.routing.amount (a,j) * w (B.clip.arc (a,j))
        else 0) = B.line.amount a * (if outer x (orient B.o a.1) then w (orient B.o a.1) else 0) := by
    rw [sum_eq_single_of_mem B.center (mem_univ _) ?_]
    · simp only [B.cut,opened,realArc,true_and,mul_ite,mul_zero]
      rfl
    · intro j _ hj
      exact ite_eq_right (fun h => hj ((B.cut _).mp h).1)
  simp only [hw]
  rw [B.sum_all (fun e => if outer x e then w e else 0)]
  simp only [weighted,mul_ite,mul_zero]

def entry := B.D.fee false (Ledger.entry B.a)
def leaving := B.D.fee true (Ledger.exitCost B.a)

def graph : RegionGraph (Hub V B.U B.G) (Joint B.E B.G) hx σ where
  toPart := { B.clip.part with cost := B.clip.billed B.entry B.leaving }
  station := Sum.inr
  flux := by
    intro w
    rw [Clip.part_net,B.outside_sum (fun e => w (.inr (e,false)) - w (.inr (e,true)))]

theorem inside_charge :
    (∑ e, B.clip.cost e * B.D.line.mass e) = insideBill x Y σ := by
  rw [Fintype.sum_prod_type,insideBill_eq,← B.sum_all]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem B.center (mem_univ _) ?_]
  · simp only [clip,realArc,true_and,ite_not]
    exact mul_comm (G := ℚ) _ _
  · intro j _ hj
    simp [clip,hj]

def total := ∑ i, (B.a i).total (B.D.p i) σ

theorem price_graph :
    ∑ e, B.graph.cost e * B.graph.mass e = insideBill x Y σ + B.total := by
  change (∑ e, B.clip.billed B.entry B.leaving e * B.clip.part.mass e) = _
  rw [Clip.fractional]
  change ((∑ e, B.clip.cost e * B.D.line.mass e) + (∑ e, B.entry e * B.D.line.mass e) +
    (∑ e, B.leaving e * B.D.line.mass e)) +
    (∑ g, Ledger.centerCost B.a g * B.D.load g) = _
  rw [B.inside_charge,entry,leaving,Ledger.fee_total,Ledger.fee_total,
    Fintype.sum_prod_type (α₁ := Fin B.n)]
  simp only [total,Tariff.total,sum_add_distrib,Ledger.localSum,side,Bool.false_eq_true,
    ite_false,ite_true,Ledger.entry,Ledger.exitCost,Ledger.centerCost,Ledger.load,add_assoc]

theorem located (i : Fin B.n) : (B.f i).zone ⊆ embed (component x (B.owner i).val) :=
  (B.F.owner i).2.1.trans (B.inside i)

end Adjusted
end ATSP.Path.Rooted
