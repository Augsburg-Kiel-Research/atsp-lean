/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ClipFlow
public import ATSP.Deletion.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both orientations with a common return plan

The local routing uses the selected orientation. All exposed stations
point to actual arcs in the original orientation.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

def directed (o : Bool) (_hx : PathFeasible s t x) : Amount (Option V) :=
  fun a => subdivide s t x (orient o a)

structure Direction (P : ReturnPlan hx R) (Y : Shore {s,t} → ℚ) where
  o : Bool
  n : ℕ
  f : Fin n → Node (directed o hx) (prices x R Y)
  F : Control f (seed P)
  owner : Fin n → R
  inside : ∀ i, F.W i ⊆ embed (component x (owner i).val)
  L : Fin n → ℚ
  diam : ∀ i, Diameter (directed o hx) (prices x R Y) (f i).zone (f i).i (f i).j (L i)
  p : ∀ i, Allocation (directed o hx) (f i).zone (F.paidInput i) (F.e i)
  rules : ∀ i, F.Rules i (p i)

theorem direction_exists (D : Setup P Y) :
    ∃ B : Direction P Y, expense B.F B.L ≤ 4 * unpaidTotal P Y := by
  rcases D.sufficient with h|h
  · exact ⟨⟨false,D.n,D.f,D.F,D.locate,D.inside,D.L,D.diam,D.left,D.left_rules⟩,h⟩
  · exact ⟨⟨true,D.n,turn ∘ D.f,opposite D.F,D.locate,D.inside,D.L,
      D.reversed_diameter,D.right,D.right_rules⟩,h⟩

theorem directed_system (hx : PathFeasible s t x) (H : System (terminals s t) (arcCost c) x Y π)
    (R : Finset V) (o : Bool) :
    System 0 (arcCost (tollMetric (prices x R Y) (nonneg H.nonneg x R)))
      (directed o hx) (prices x R Y) (halfPrice (prices x R Y)) := by
  have hh := system hx H R
  cases o with
  | false => exact hh
  | true =>
    apply toll_system (Rank.rev_feasible (subdivide_feasible hx)) _ _ hh.laminar
    · exact fun A hp => Local.reversed_strong (hh.strong A hp)
    · intro A hp
      change outgoing (subdivide s t x) A.val = 1
      rw [cut_balance (subdivide_feasible hx).balance]
      exact hh.tight _ hp

omit [DecidableEq V] in
theorem orient_equiv (o : Bool) (w : Arc V → ℚ) :
    ∑ a, w (orient o a) = ∑ a, w a := by
  cases o with
  | false => rfl
  | true => exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

namespace Direction
open Network.Portions Network.Stages
open scoped Classical

variable (B : Direction P Y)

abbrev A := Layout.Labels B.p
abbrev E := Link B.A (B.n+B.n)
abbrev G := Gate B.n
abbrev U := Network.Stages.Place (Option V) B.A (B.n+B.n)
abbrev Z := Joint B.E B.G → ℚ
abbrev line := lines (directed B.o hx) (Layout.table B.p)
abbrev routing := Layout.route B.p B.F.feasible
abbrev center := Layout.center B.n

def realArc (e : B.E) := orient B.o e.1.1

def opened (e : B.E) : Prop := e.2 = B.center ∧ outer x (B.realArc e)

def clip : Clip V B.routing.network where
  o := B.o
  cut e := decide (B.opened e)
  arc := B.realArc
  cost e := if e.2 = B.center ∧ ¬outer x (B.realArc e) then tollAt Y (B.realArc e) else 0
  gate := gateCost B.f B.L

theorem cut (e : B.E) : B.clip.cut e ↔ B.opened e := decide_eq_true_iff

theorem sum_all (w : Arc V → ℚ) :
    ∑ a : B.A, B.line.amount a * w (orient B.o a.1) =
      2 * ∑ e, subdivide s t x e * w e := by
  rw [← orient_equiv B.o (fun e => subdivide s t x e * w e),mul_sum]
  have h := aggregate (zero_mem _ (Layout.table B.p)) B.F.feasible.nonneg
    (mass_mem _ (Layout.table B.p)) (fun e => w (orient B.o e)) 2
  exact h.trans (sum_congr rfl fun e _ => mul_assoc _ _ _)

theorem outside_sum (w : Arc V → ℚ) :
    (∑ e : B.E, if B.clip.cut e then B.routing.network.amount e * w (B.clip.arc e) else 0) =
      2 * ∑ e, weighted x s t w e := by
  rw [Fintype.sum_prod_type]
  have hw (a : B.A) :
      (∑ j, if B.clip.cut (a,j) then B.routing.network.amount (a,j) * w (B.clip.arc (a,j))
        else 0) = B.line.amount a * (if outer x (orient B.o a.1) then w (orient B.o a.1) else 0) := by
    rw [sum_eq_single_of_mem B.center (mem_univ _) ?_]
    · simp only [B.cut,opened,realArc,true_and,mul_ite,mul_zero]
      rfl
    · intro j _ hj
      exact ite_eq_right (fun h => hj ((B.cut _).mp h).1)
  simp only [hw]
  rw [B.sum_all (fun e => if outer x e then w e else 0)]
  simp only [weighted,mul_ite,mul_zero]

def graph : RegionGraph (Hub V B.U B.G) (Joint B.E B.G) hx 2 where
  toPart := B.clip.part
  station := Sum.inr
  flux := by
    intro w
    rw [Clip.part_net,B.outside_sum (fun e => w (.inr (e,false)) - w (.inr (e,true)))]

theorem price_graph :
    ∑ e, B.graph.cost e * B.graph.mass e = insideBill x Y 2 + expense B.F B.L := by
  rw [show B.graph.toPart = B.clip.part from rfl,Clip.clip_price]
  refine congrArg₂ (· + ·) ?_ (gate_bill B.f B.L B.F.paidInput B.F.e)
  rw [Fintype.sum_prod_type,insideBill_eq,← B.sum_all]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem B.center (mem_univ _) ?_]
  · simp only [clip,realArc,true_and,ite_not]
    exact mul_comm (G := ℚ) _ _
  · intro j _ hj
    simp [clip,hj]

theorem located (i : Fin B.n) : (B.f i).zone ⊆ embed (component x (B.owner i).val) :=
  (B.F.owner i).2.1.trans (B.inside i)

end Direction
end ATSP.Path.Rooted
