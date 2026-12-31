/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Prices
public import ATSP.Local.Plan
public import ATSP.Network.Rank
public import ATSP.Scale.Rerouting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The four boundary capacities on original arc labels -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset V} {x φ : Amount V}

def capacity (x φ : Amount V) (T : Finset V) (q : Port V) :=
  let a := if q.1 then q.2.2 else q.2.2.swap
  (if q.2.1 then φ a else x a - φ a) * enters T q.2.2

omit [Fintype V] in
theorem capacity_nn (hn : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a) (T : Finset V) (q : Port V) :
    0 ≤ capacity x φ T q := by
  unfold capacity
  dsimp only
  apply mul_nonneg
  · split
    · exact hn _
    · exact sub_nonneg.mpr (hu _)
  · unfold enters
    split <;> simp

omit [Fintype V] in
theorem capacity_loc (q : Port V) (h : 0 < capacity x φ T q) :
    q.2.2.2 ∈ T ∧ q.2.2.1 ∉ T := by
  by_contra hn
  simp [capacity,enters,hn] at h

theorem boundary_mass (x : Amount V) (T : Finset V) (head : Bool) :
    (∑ a, capacity x x T (head,true,a)) =
      if head then incoming x T else outgoing x T := by
  cases head
  · exact incoming_eq (rev x) T
  · exact incoming_eq x T

theorem lower_total (x φ : Amount V) (T : Finset V) (head : Bool) :
    (∑ a, capacity x φ T (head,true,a)) =
      if head then incoming φ T else outgoing φ T :=
  boundary_mass φ T head

omit [Fintype V] in
theorem capacity_add (x φ : Amount V) (T : Finset V) (head : Bool) (a : V × V) :
    capacity x φ T (head,true,a) + capacity x φ T (head,false,a) =
      capacity x x T (head,true,a) := by
  simp only [capacity,↓reduceIte,Bool.false_eq_true,← add_mul,add_sub_cancel]

theorem total_ge (hx : TourFeasible x) (ht : T.Nonempty) (hp : T ≠ univ) (head : Bool) :
    1 ≤ ∑ a, capacity x x T (head,true,a) := by
  rw [boundary_mass,cut_balance hx.balance,ite_self]
  exact hx.cut T ht hp

theorem lower_upper (hx : TourFeasible x) (ht : T.Nonempty) (hp : T ≠ univ) (head : Bool)
    (φ : Amount V) :
    1 ≤ (∑ a, capacity x φ T (head,true,a)) + ∑ a, capacity x φ T (head,false,a) := by
  rw [← sum_add_distrib]
  simp only [capacity_add]
  exact total_ge hx ht hp head

omit [Fintype V] in
theorem unmarked (x : Amount V) (T : Finset V) (head : Bool) (a : V × V) :
    capacity x 0 T (head,false,a) = capacity x x T (head,true,a) := by
  simp [capacity]

end ATSP.Local
