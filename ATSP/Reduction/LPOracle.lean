/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Oracle
public import ATSP.LP.Optima
public import ATSP.Network.Realization
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From a tour LP guarantee to the improvement oracle

A spanning closed walk gives a feasible point even when it has consecutive
copies of a vertex. Delete its loops in the arc count matrix.
-/

@[expose] public section
namespace ATSP.Reduction
open Finset Network Cslib.Algorithms.Lean.TSP

variable {V : Type*} [DecidableEq V] {s : V} {xs : List V} {U : Finset V}

def offDiag (x : Amount V) : Amount V := fun e => if e.1 = e.2 then 0 else x e

theorem crossing_arc (hs : s ∉ U) {v : V} (hv : v ∈ U) (h : v ∈ xs) :
    ∃ i ∈ U, ∃ j ∉ U, 1 ≤ visits s xs (j,i) := by
  induction xs generalizing s with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a ∈ U
    · refine ⟨a,ha,s,hs,?_⟩
      rw [visits,Pi.add_apply,Pi.single_eq_same]
      exact le_add_of_nonneg_right ((visits_integral _ _).nonneg _)
    · obtain ⟨i,hi,j,hj,he⟩ := ih ha ((List.mem_cons.mp h).resolve_left (fun hn => ha (hn ▸ hv)))
      refine ⟨i,hi,j,hj,he.trans ?_⟩
      rw [visits,Pi.add_apply]
      exact le_add_of_nonneg_left (by simp [Pi.single_apply]; split <;> simp)

variable [Fintype V]

theorem offDiag_div (x : Amount V) (i : V) : div (offDiag x) i = div x i := by
  unfold div
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [offDiag,h,eq_comm]

theorem offDiag_price (c : DirectedMetric V) (x : Amount V) :
    price c.cost (offDiag x) = price c.cost x := by
  unfold price
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [offDiag,h,c.diag]

theorem spanning_tour_lp (h : Spans s s xs) : TourFeasible (offDiag (visits s (xs++[s]))) := by
  let z := offDiag (visits s (xs++[s]))
  have hn : ∀ a, 0 ≤ z a := by
    intro a
    unfold z offDiag
    split
    · exact le_rfl
    · exact (visits_integral _ _).nonneg _
  rw [Prices.tour_iff s]
  refine ⟨⟨hn,?_,?_⟩,fun i => by simp [offDiag]⟩
  · intro i
    have hh := visits_boundary s (xs++[s]) i
    rw [Piece.finish_last,sub_self] at hh
    rw [offDiag_div]
    exact hh
  · intro S
    obtain ⟨v,hv⟩ := S.property.1
    have hs := disjoint_singleton_right.mp S.property.2
    have hne : v ≠ s := fun he => hs (he ▸ hv)
    obtain ⟨i,hi,j,hj,hh⟩ := crossing_arc hs hv (List.mem_append_left [s] (h _ hne hne))
    have hj' : j ∈ univ \ S.val := mem_sdiff.mpr ⟨mem_univ _,hj⟩
    have he : z (j,i) = visits s (xs++[s]) (j,i) :=
      ite_eq_right (show j ≠ i from fun he => hj (he.symm ▸ hi))
    rw [← he] at hh
    exact hh.trans ((single_le_sum (f := fun k => z (k,i)) (fun _ _ => hn _) hj').trans
      (single_le_sum (f := fun v => ∑ k ∈ univ \ S.val, z (k,v))
        (fun _ _ => sum_nonneg fun _ _ => hn _) hi))

theorem lp_to_tour {c : DirectedMetric V} {α : ℚ} {ys : List V}
    (h : ∀ x, TourFeasible x → walkCost c.cost s ys s ≤ α * price c.cost x)
    (hx : Spans s s xs) : walkCost c.cost s ys s ≤ α * walkCost c.cost s xs s := by
  simpa only [offDiag_price,visits_cost,Piece.charge_last] using h _ (spanning_tour_lp hx)

omit [Fintype V] in
theorem oracle_of_lp {c : DirectedMetric V} {α : ℚ} (ha : 0 ≤ α)
    {solve : (U : Finset V) → U → List U}
    (h : ∀ U : Finset V, ∀ s : U, Hamiltonian s s (solve U s) ∧
      ∀ x, TourFeasible x → walkCost (onPart c U).cost s (solve U s) s ≤
        α * price (onPart c U).cost x) : TourOracle c α (embed solve) :=
  Subtour.oracle (fun U s => ⟨(h U s).1,fun _ hy => lp_to_tour (h U s).2 hy.1⟩) ha

end ATSP.Reduction
