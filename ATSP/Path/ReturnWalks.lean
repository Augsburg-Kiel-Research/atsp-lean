/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ReturnGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realization of the fixed return graph on the original support -/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable (C : Chain hx R) (P : ReturnPlan hx R) (T : Table x Y) (d : Metrics x) {σ : ℚ}

def locate (t : V) (b : Station V) := (if b.2 then b.1.2 else b.1.1).getD t

def address (P : ReturnPlan hx R) : Place R → V
  | .inl b => locate t b
  | .inr (v,false) => (P.middle v).start.val
  | .inr (v,true) => (P.middle v).stop.val

def demand (P : ReturnPlan hx R) : Ticket C → Finset V
  | .inr (.inr (.inr (.inl v))) => (P.middle v).visits
  | _ => ∅

theorem destination (a : Crossing hx R) :
    address P (.inl (arr (some a),true)) = (C.pair a.1 a.2).val.1.val := by
  rw [arr_eq C]; rfl

theorem crossing_route (a : Crossing hx R) (h : a.2.val.2 ≠ none) :
    ∃ l, SupportWalk x (address P (.inl (dep (some a),false)))
        (address P (.inl (arr (some a),true))) l ∧
      Network.charge (toll Y) (address P (.inl (dep (some a),false))) l ≤
        tollAt Y (dep (some a)) := by
  obtain ⟨j,hj,_,he⟩ := (exit_cases hx a.1.val a.2).resolve_left (fun g => h g.2)
  rw [arr,ite_eq_right h,dep,hj]
  exact ⟨[j],⟨List.isChain_cons_cons.mpr ⟨he,List.isChain_singleton _⟩,rfl⟩,(add_zero _).le⟩

theorem closing_address (r : Crossing hx R) (h : r.2.val.2 = none) :
    address P (ticket C (.inl (some r))).1 = t ∧
    address P (ticket C (.inl (some r))).2 = s := by
  rw [ticket,last_dep r h,arr,ite_eq_left h]
  exact ⟨rfl,rfl⟩

theorem realize (hr : Representatives x R) (hd : Internal Y d)
    (hy : ∀ A, 0 ≤ Y A) (r : Crossing hx R) (h : r.2.val.2 = none)
    (e : Ticket C) (hne : e ≠ .inl (some r)) :
    ∃ l, SupportWalk x (address P (ticket C e).1) (address P (ticket C e).2) l ∧
      Network.charge (toll Y) (address P (ticket C e).1) l ≤ receipt C P T d e ∧
      demand C P e ⊆ (address P (ticket C e).1 :: l).toFinset := by
  rcases e with (_|a)|a|a|v|a
  · exact ⟨[],⟨List.isChain_singleton _,rfl⟩,le_rfl,empty_subset _⟩
  · have hh : a.2.val.2 ≠ none := by
      intro he
      exact hne (congrArg Sum.inl (dep_injective hx hr ((last_dep a he).trans (last_dep r h).symm)))
    obtain ⟨l,hl,hc⟩ := crossing_route (Y := Y) P a hh
    exact ⟨l,hl,hc,empty_subset _⟩
  · obtain ⟨l,hl,hc⟩ := hd.leg a.1.val a.2.val.1 (P.middle a.1).start
    exact ⟨l,hl.walk,hc.le,empty_subset _⟩
  · obtain ⟨l,hl,hc⟩ := hd.leg _ (P.middle (C.next a.1)).stop (C.pair a.1 a.2).val.1
    refine ⟨l,?_,hc.le,empty_subset _⟩
    rw [ticket,destination C P]
    exact hl.walk
  · exact ⟨_,(P.middle v).route.walk,le_rfl,Subset.rfl⟩
  · obtain ⟨l,hl,hc⟩ := T.optional hd hy (C.next a.1.1).val a.2.val.1
      (C.pair a.1.1 a.1.2).val.1
    refine ⟨l,?_,hc,empty_subset _⟩
    rw [ticket,destination C P]
    exact hl.walk

end ATSP.Path.Rooted
