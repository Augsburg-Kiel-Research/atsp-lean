/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Components
public import ATSP.Network.RankQuotient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Subdivision of the artificial return before taking an exterior quotient -/

@[expose] public section
namespace ATSP.Path
open Finset Prices Rank

variable {V : Type*} [DecidableEq V]

/-- Insert a fresh vertex on the artificial arc, retaining parallel
arcs between the terminals in the ordinary part of the graph. -/
def subdivide (s t : V) (x : Amount V) : Amount (Option V)
  | (none,none) => 0
  | (none,some j) => if j = s then 1 else 0
  | (some i,none) => if i = t then 1 else 0
  | (some i,some j) => x (i,j)

variable [Fintype V] {s t : V} {x : Amount V}

theorem incoming_subdivide (s t : V) (x : Amount V) (S : Finset (Option V)) (hs : none ∉ S) :
    incoming (subdivide s t x) S = incoming x (pre some S) +
      (if s ∈ pre some S then 1 else 0) := by
  rw [← incoming_eq,← incoming_eq,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_option,subdivide,zero_mul,zero_add]
  have hi (i : V) : enters S (some i,none) = 0 := by simp [enters,hs]
  simp only [hi,mul_zero,zero_add,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [add_comm]
  simp [enters,hs,pre]

theorem subdivide_feasible (hx : PathFeasible s t x) : TourFeasible (subdivide s t x) := by
  have bal (v : Option V) : div (subdivide s t x) v = 0 := by
    cases v with
    | none => simp [div,Fintype.sum_option,subdivide]
    | some i =>
      have h := hx.balance i
      unfold div at h
      simp only [div,Fintype.sum_option,subdivide]
      linarith
  have bound (S : Finset (Option V)) (h : S.Nonempty) (ho : none ∉ S) :
      1 ≤ incoming (subdivide s t x) S := by
    rw [incoming_subdivide s t x S ho]
    let A : Finset V := pre some S
    by_cases hs : s ∈ A
    · rw [ite_eq_left hs]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hx.nonneg _)
    · have hA : A.Nonempty := by
        obtain ⟨_|i,hi⟩ := h
        · exact (ho hi).elim
        · exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      have hh := ((pathFeasible_iff_closePath hx.distinct hx.nonneg).mp hx).cut _ hA
        (fun e => hs (e.symm ▸ mem_univ s))
      rw [incoming_closePath,ite_eq_right (fun k => hs k.1)] at hh
      rw [ite_eq_right hs]
      exact hh
  refine ⟨?_,?_,bal,fun S h hs => ?_⟩
  · rintro ⟨_|i,_|j⟩ <;> simp [subdivide,hx.nonneg] <;> split <;> simp
  · rintro (_|i) <;> simp [subdivide,hx.diag]
  · by_cases ho : none ∈ S
    · rw [← outgoing_compl,cut_balance bal]
      exact bound _ (sdiff_nonempty.mpr fun h => hs (Subset.antisymm (subset_univ S) h))
        (fun h => (mem_sdiff.mp h).2 ho)
    · exact bound S h ho

/-- Identify the whole exterior with the subdivision vertex. -/
def collapse (S : Finset V) : Option V → Option S
  | none => none
  | some i => if h : i ∈ S then some ⟨i,h⟩ else none

omit [Fintype V] in
theorem collapse_surjective (S : Finset V) : Function.Surjective (collapse S) := by
  rintro (_|⟨i,hi⟩)
  · exact ⟨none,rfl⟩
  · exact ⟨some i,by simp [collapse,hi]⟩

omit [Fintype V] in
theorem collapse_some {S : Finset V} (u : Option V) (j : S) :
    collapse S u = some j ↔ u = some j.val := by
  cases u with
  | none => simp [collapse]
  | some i =>
    obtain ⟨j,hj⟩ := j
    by_cases hi : i ∈ S
    · simp [collapse,hi]
    · have hn : i ≠ j := fun h => hi (h.symm ▸ hj)
      simp [collapse,hi,hn]

omit [Fintype V] in
theorem collapse_none (S : Finset V) (u : V) : collapse S (some u) = none ↔ u ∉ S := by
  by_cases hu : u ∈ S <;> simp [collapse,hu]

def interior (S : Finset V) (x : Amount V) : Amount S := fun e => x (e.1.val,e.2.val)

theorem projected_internal (hx : PathFeasible s t x) (S : Finset V) (i j : S) :
    project (collapse S) (subdivide s t x) (some i,some j) = x (i.val,j.val) := by
  by_cases h : i = j
  · simp [project,h,hx.diag]
  simp only [project,Option.some.injEq,h,ite_false,sum_filter,Fintype.sum_prod_type,
    ends,Prod.mk.injEq,collapse_some,ite_and]
  rw [sum_eq_single_of_mem (some i.val) (mem_univ _) ?_]
  · simp [subdivide]
  · intro k _ hne
    simp [hne]

theorem projected_entry (s t : V) (x : Amount V) (S : Finset V) (j : S) :
    project (collapse S) (subdivide s t x) (none,some j) =
      (if j.val = s then 1 else 0) + ∑ i, if i ∈ S then 0 else x (i,j.val) := by
  simp only [project,reduceCtorEq,ite_false,sum_filter,Fintype.sum_prod_type,
    ends,Prod.mk.injEq,collapse_some,ite_and]
  simp only [sum_ite_eq',mem_univ,ite_true,sum_ite_irrel,sum_const_zero]
  rw [Fintype.sum_option]
  simp [collapse_none,subdivide,show collapse S none = none from rfl,ite_not]

theorem projected_exit (s t : V) (x : Amount V) (S : Finset V) (i : S) :
    project (collapse S) (subdivide s t x) (some i,none) =
      (if i.val = t then 1 else 0) + ∑ j, if j ∈ S then 0 else x (i.val,j) := by
  simp only [project,reduceCtorEq,ite_false,sum_filter,Fintype.sum_prod_type,
    ends,Prod.mk.injEq,collapse_some,ite_and]
  rw [sum_eq_single_of_mem (some i.val) (mem_univ _) ?_]
  · simp only [ite_true,Fintype.sum_option]
    simp [collapse_none,subdivide,show collapse S none = none from rfl,ite_not]
  · intro k _ hne
    simp [hne]

end ATSP.Path
