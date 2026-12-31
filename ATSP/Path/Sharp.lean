/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.SelectPath
public import ATSP.Reduction.FromTour
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The prescribed-endpoint results of Appendices H and I -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open Prices Cslib.Algorithms.Lean.TSP

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {ε : ℚ}

/-- Proposition 6 with equal participation on all ports. -/
theorem equal_ports (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ u, PathFeasible s t u →
      walkCost c.cost s ys t ≤ 9.188194 * price c.cost u := by
  obtain ⟨x,hx,opt,Y,π,L,H,_,_,pair,_⟩ := two_paths c hst
  obtain ⟨R,hr⟩ := representatives x
  obtain ⟨C⟩ := chain_exists hr hx
  obtain ⟨d,hd⟩ := internal_metrics x H.nonneg
  obtain ⟨T⟩ := table_exists H
  obtain ⟨_,m,_,hs⟩ := savings T hr hx H hd pair (show (1:ℚ) ≤ 2.807 by norm_num)
  let P := ReturnPlan.ordinary hx R m
  have he : 1.807 * max (2.807 * ∑ v ∈ R, T.diameter v)
      (2.807 * metPrice Y L - ∑ v ∈ R, T.diameter v) -
      2 * ((∑ A, Y A) - (π t - π s)) ≤ 3.807 * P.saving C Y d 2.807 := by
    unfold P
    rw [path_value H,ReturnPlan.ordinary_saving]
    linarith only [hs]
  obtain ⟨ys,hy,hcost⟩ := PathRounding.apply (Fractional.round (fractional c s t)) C d T P H pair hr hd
  have hn : 0 ≤ (∑ A, Y A) - (π t - π s) := by
    rw [path_value H]
    exact sum_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (c.nonneg i j) (hx.nonneg (i,j))
  have bound : walkCost c.cost s ys t ≤ 9.188194 * ((∑ A, Y A) - (π t - π s)) := by
    refine (equal_port_estimate ?_ he (pair.lower H) (pair.covered H.nonneg) hn).2
    rw [show (3.807:ℚ) - 1 = 2.807 by norm_num] at hcost
    linarith only [hcost]
  rw [path_value H] at bound
  exact ⟨ys,hy,fun u hu => by linarith only [bound,opt u hu]⟩

/-- Two improvement calls at the tolerance of Appendix I.7 can be applied
to the output of Theorem 3 and preserve its LP guarantee. -/
theorem improve_path (c : DirectedMetric V) (hst : s ≠ t) (he : 0 < ε)
    {solve : Finset V → V → List V} (ho : Reduction.TourOracle c 5.664071 solve) :
    ∃ ys, Hamiltonian s t ys ∧ Ratio c s t ys ∧
      ∀ z, Hamiltonian s t z → walkCost c.cost s ys t ≤ (5.664071+ε)*walkCost c.cost s z t := by
  have ht : 0 < tolerance ε := div_pos he (by linarith)
  exact both_guarantees c hst (fractional c s t) (Rooted.fractional_double c s t) he
    (Reduction.lemma_ten (by norm_num) ht ho)

theorem improve_from_selection (c : DirectedMetric V) (hst : s ≠ t) (he : 0 < ε)
    (sel : ∀ U : Finset V, Scaled.TourSelect U) :
    ∃ ys, Hamiltonian s t ys ∧ Ratio c s t ys ∧
      ∀ z, Hamiltonian s t z → walkCost c.cost s ys t ≤ (5.664071+ε)*walkCost c.cost s z t := by
  obtain ⟨sub,hs⟩ := Reduction.solver_exists c sel
  have ho := hs.oracle Reduction.tourFactor_ge
  rw [show Reduction.tourFactor = 5.664071 by norm_num [Reduction.tourFactor]] at ho
  exact improve_path c hst he ho

end ATSP.Path.Short
