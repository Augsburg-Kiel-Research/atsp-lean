/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateCompare
public import ATSP.Runtime.Offer
public import ATSP.Local.Collection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Searching the three tariffs and the allowed reservation sides

The complete test for a branch is an ordinary signed feasibility
problem. Only the returned point is used in the network.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Gate
open Finset Prices Deletion Rank ATSP.Path Scaled Local

variable {V : Type} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {σ τ L W U : ℚ} {H : Node x Y}
    {edge : V → V → ℚ} {vs : List V} {C : ℚ} {z : Data V}

open OfferLP

def first {α : Type*} (P : α → Prop) [DecidablePred P]
    (l : List α) (h : ∃ i ∈ l, P i) : {i // i ∈ l ∧ P i} :=
  match l with
  | [] => False.elim (by simp at h)
  | a :: l =>
    if ha : P a then ⟨a,List.mem_cons_self,ha⟩
    else
      let q := first P l (by
        obtain ⟨i,hi,hp⟩ := h
        exact ⟨i,(List.mem_cons.mp hi).resolve_left (fun e => ha (e ▸ hp)),hp⟩)
      ⟨q.val,List.mem_cons_of_mem _ q.property.1,q.property.2⟩

/-- Test the branches in order and retain the successful answer. -/
def takeFirst {α β : Type} (run : α → Option β) (l : List α)
    (h : ∃ i ∈ l, (run i).isSome = true) :
    {a : α × β // run a.1 = some a.2} :=
  match l with
  | [] => False.elim (by simp at h)
  | i :: l =>
    match he : run i with
    | some p => ⟨(i,p),he⟩
    | none => takeFirst run l (by
        obtain ⟨j,hj,hp⟩ := h
        refine ⟨j,(List.mem_cons.mp hj).resolve_left ?_,hp⟩
        intro e
        rw [e,he] at hp
        contradiction)

structure Oracle (V : Type) [DecidableEq V] [Fintype V] where
  solve : (u : Input V) → Option (Plan u.cap u.τ)
  sound : ∀ u p, solve u = some p → u.Fits p
  complete : ∀ u p, u.Fits p → (solve u).isSome

def tariffs : List (Option Bool) := [none,some false,some true]

theorem present (k : Option Bool) : k ∈ tariffs := by
  rcases k with _|(_|_) <;> simp [tariffs]

variable {α : Type} {ord : List α} {mode : α → Mode V}

structure Quote (H : Node x Y) (φ : Amount V) (σ τ C : ℚ) (mode : α → Mode V) where
  i : α
  p : Plan (capacity x φ H.zone) τ
  a : Tariff V
  covers : a.Covers p H
  cost : a.total p σ ≤ C
  branch : (mode i).Accepts p

def quote (o : Oracle V) (hz : Valid H z) (hs : 0 ≤ σ) (ord : List α)
    (mode : α → Mode V) (has : ∃ i ∈ ord, ∃ u : Offer H φ σ τ C, (mode i).Accepts u.p) :
    Quote H φ σ τ C mode := by
  let input (i : α × Option Bool) : Input V :=
    ⟨capacity x φ H.zone,τ,menu z H.i H.j i.2,σ,C,mode i.1,decide (i.2 = some false)⟩
  let good (i : α × Option Bool) := (o.solve (input i)).isSome
  have found : ∃ i ∈ ord.product tariffs, good i = true := by
    obtain ⟨i,hi,u,hu⟩ := has
    obtain ⟨k,off,le⟩ := hz.cheaper hs u
    exact ⟨(i,k),List.mem_product.mpr ⟨hi,present _⟩,
      o.complete (input (i,k)) u.p ⟨le,hu,fun h => off (of_decide_eq_true h)⟩⟩
  let run (i : α × Option Bool) : Option (Plan (capacity x φ H.zone) τ) := o.solve (input i)
  let q := takeFirst run
    (ord.product tariffs) found
  let j := q.val.1
  let p := q.val.2
  have ff := o.sound (input j) p q.property
  exact ⟨j.1,p,menu z H.i H.j j.2,
    hz.covers p (fun h => ff.vacant (decide_eq_true h)),ff.cost,ff.branch⟩

def sides : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

theorem in_sides (b f : Bool) : (b,f) ∈ sides := by
  cases b <;> cases f <;> simp [sides]

theorem trials (l : List α) (h : l.length ≤ 4) : (l.product tariffs).length ≤ 12 := by
  refine (List.length_product l tariffs).trans_le ?_
  change l.length * 3 ≤ 12
  omega

end ATSP.Runtime.Gate
