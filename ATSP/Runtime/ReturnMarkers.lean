/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnProject
public import ATSP.Runtime.NormalizeBlocks
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact positive shores for deletion on the subdivided support -/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Path.Rooted Prices
open ATSP.Prices.Compact (Point)

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {R : Finset V} {p : Point V} {vs : List V} {π : V → ℚ} {c : DirectedMetric V}

def markedPrice (x : Amount V) (R : Finset V) (p : Point V) (s t : V) (A : Region V) :=
  markedSum x R p s t (fun S => if S = A.val then 1 else 0)

theorem markedPrice_eq (x : Amount V) (R : Finset V) (p : Point V) (s t : V) :
    markedPrice x R p s t = Rooted.prices x R (Compact.prices p {s,t}) := by
  funext A
  simp only [markedPrice,markedSum_eq,mul_ite,mul_one,mul_zero,Subtype.val_inj,
    sum_ite_eq',mem_univ,ite_true]

theorem markedEdge_price (x : Amount V) (R : Finset V) (p : Point V) (s t : V) :
    markedEdge x R p s t = toll (markedPrice x R p s t) := by
  rw [markedPrice_eq,markedEdge_eq]

theorem marked_nonneg (hn : ∀ A, 0 ≤ Compact.prices p {s,t} A) (x : Amount V)
    (R : Finset V) : ∀ A, 0 ≤ markedPrice x R p s t A := by
  rw [markedPrice_eq]
  exact Rooted.nonneg hn x R

theorem marked_system (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x (Compact.prices p {s,t}) π) (R : Finset V) :
    System 0 (arcCost (tollMetric (markedPrice x R p s t) (marked_nonneg H.nonneg x R)))
      (subdivide s t x) (markedPrice x R p s t) (halfPrice (markedPrice x R p s t)) := by
  simp only [markedPrice_eq]
  exact Rooted.system hx H R

def candidates (vs : List V) (x : Amount V) (R : Finset V) (p : Point V) (s t : V) :=
  (Paths.positiveList vs p {s,t}).map embed ++
    (members vs R).map (fun v => embed (region x v.val))

def markedList (vs : List V) (x : Amount V) (R : Finset V) (p : Point V) (s t : V) :=
  (candidates vs x R p s t).filter fun S => decide
    (0 < if h : S.Nonempty ∧ Disjoint S {none} then markedPrice x R p s t ⟨S,h⟩ else 0)

theorem marked_active (full : ∀ i, i ∈ vs) (x : Amount V) (R : Finset V) (p : Point V)
    (s t : V) :
    Reach.Active (markedList vs x R p s t).toFinset (markedPrice x R p s t) := by
  intro S
  rw [List.mem_toFinset,markedList,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,h⟩
    split at h
    · next hs => exact ⟨⟨S,hs⟩,rfl,h⟩
    · exact (lt_irrefl _ h).elim
  · rintro ⟨A,rfl,h⟩
    refine ⟨?_,by rw [dite_eq_left A.property]; exact h⟩
    rw [markedPrice_eq] at h
    obtain ⟨a,ha,rfl⟩ := Rooted.supported h
    cases a with
    | inl a =>
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨a.val,(Paths.positiveList_mem full).mpr ⟨a,rfl,ha⟩,rfl⟩)
    | inr v =>
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨v,members_full full R _,by rw [region_eq]; rfl⟩)

theorem marked_count (vs : List V) (x : Amount V) (R : Finset V) (p : Point V) (s t : V) :
    (markedList vs x R p s t).length ≤ vs.length * vs.length + vs.length := by
  refine (List.length_filter_le _ _).trans ?_
  simp only [candidates,List.length_append,List.length_map,Paths.positiveList,members,sublist,
    List.length_attachWith]
  exact Nat.add_le_add ((List.length_filter_le _ _).trans_eq
    (by rw [List.length_map]; exact List.length_product vs vs)) (List.length_filter_le _ _)

end ATSP.Runtime.Return
