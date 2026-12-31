/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.PortLabels
public import ATSP.Path.Arms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Positive port labels

Labels of mass zero were convenient in the explicit quotient. Remove them
before taking extrema, preserving all expectations and the closed network.
-/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V E F : Type*} [Fintype E] [Fintype F]

abbrev Ports.Active (Q : Ports V F) := {i : F // 0 < Q.mass i}

theorem Ports.sum_active (Q : Ports V F) (f : F → ℚ) (hz : ∀ i, Q.mass i = 0 → f i = 0) :
    ∑ i : Q.Active, f i.val = ∑ i, f i := by
  let S := univ.filter (fun i => 0 < Q.mass i)
  rw [← sum_subtype S (p := fun i => 0 < Q.mass i) (fun i => by simp [S]) f]
  refine sum_subset (subset_univ _) fun i _ hi => hz i ?_
  exact le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (Q.nonneg _)

def Ports.trim (Q : Ports V F) : Ports V Q.Active where
  loc i := Q.loc i.val
  mass i := Q.mass i.val
  nonneg i := i.property.le
  unit := (Q.sum_active Q.mass fun _ h => h).trans Q.unit

theorem Ports.trim_mean (Q : Ports V F) (f : V → ℚ) : Q.trim.mean f = Q.mean f :=
  Q.sum_active (fun i => Q.mass i * f (Q.loc i)) (fun _ h => by rw [h,zero_mul])

theorem Ports.trim_at [DecidableEq V] (Q : Ports V F) (v : V) :
    Q.trim.atVertex v = Q.atVertex v :=
  Q.sum_active (fun i => if Q.loc i = v then Q.mass i else 0) (fun _ h => by simp [h])

theorem closed_trim [DecidableEq V] (P : Ports V E) (Q : Ports V F) (x : Amount V) :
    closed P.trim Q.trim x = closed P Q x := by
  funext a
  rcases a with ⟨_|i,_|j⟩ <;> simp only [closed,Ports.trim_at]

variable [Fintype V] [DecidableEq V] {s t : V} {x : Amount V}

abbrev Entrances (hx : PathFeasible s t x) (v : V) := (entryPorts hx v).Active
abbrev Exits (hx : PathFeasible s t x) (v : V) := (exitPorts hx v).Active

theorem entrance_cases (hx : PathFeasible s t x) (v : V) (a : Entrances hx v) :
    (a.val.1.val = s ∧ a.val.2 = none) ∨
    ∃ j, a.val.2 = some j ∧ j ∉ component x v ∧ 0 < x (j,a.val.1.val) := by
  obtain ⟨⟨i,_|j⟩,hi⟩ := a
  · left
    change 0 < (if i.val = s then (1:ℚ) else 0) at hi
    exact ⟨by split at hi; assumption; exact (lt_irrefl _ hi).elim,rfl⟩
  · right
    change 0 < (if j ∈ component x v then 0 else x (j,i.val)) at hi
    split at hi
    · exact (lt_irrefl _ hi).elim
    · next hj => exact ⟨j,rfl,hj,hi⟩

theorem exit_cases (hx : PathFeasible s t x) (v : V) (a : Exits hx v) :
    (a.val.1.val = t ∧ a.val.2 = none) ∨
    ∃ j, a.val.2 = some j ∧ j ∉ component x v ∧ 0 < x (a.val.1.val,j) := by
  obtain ⟨⟨i,_|j⟩,hi⟩ := a
  · left
    change 0 < (if i.val = t then (1:ℚ) else 0) at hi
    exact ⟨by split at hi; assumption; exact (lt_irrefl _ hi).elim,rfl⟩
  · right
    change 0 < (if j ∈ component x v then 0 else x (i.val,j)) at hi
    split at hi
    · exact (lt_irrefl _ hi).elim
    · next hj => exact ⟨j,rfl,hj,hi⟩

theorem entrance_fixed (hx : PathFeasible s t x) {v : V} (hs : s ∈ component x v)
    (a : Entrances hx v) : a.val.1.val = s := by
  rcases entrance_cases hx v a with h|⟨j,_,hj,he⟩
  · exact h.1
  have hp := enter_older he a.val.1.property hj
  exact ((mem_older.mp hp).2 ((mem_component.mp hs).2.trans (from_source hx j))).elim

theorem exit_fixed (hx : PathFeasible s t x) {v : V} (ht : t ∈ component x v)
    (a : Exits hx v) : a.val.1.val = t := by
  rcases exit_cases hx v a with h|⟨j,_,hj,he⟩
  · exact h.1
  exact (hj (mem_component.mpr ⟨(to_sink hx j).trans (mem_component.mp ht).1,
    (mem_component.mp a.val.1.property).2.tail he⟩)).elim

end ATSP.Path
