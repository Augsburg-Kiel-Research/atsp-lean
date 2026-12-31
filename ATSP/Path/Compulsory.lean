/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Double
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The compulsory-return comparison of Proposition 4

Compare the table choice and the joined sections before rounding.
Bounding each arm by its own component diameter suffices here.
-/

@[expose] public section
namespace ATSP.Path.Rooted
open Finset Prices Cslib.Algorithms.Lean.TSP
variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V}

theorem compulsory_path (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ u, PathFeasible s t u →
      walkCost c.cost s ys t ≤ 19 / 2 * price c.cost u := by
  obtain ⟨x,hx,opt,Y,π,L,H,_,_,pair,_⟩ := two_paths c hst
  obtain ⟨R,hr⟩ := representatives x
  obtain ⟨C⟩ := chain_exists hr hx
  obtain ⟨d,hd⟩ := internal_metrics x H.nonneg
  obtain ⟨T⟩ := table_exists H
  obtain ⟨f,g,peaks⟩ := peaks_exist hx d
  have hf : ∑ v ∈ R, f v ≤ ∑ v ∈ R, T.diameter v := by
    refine sum_le_sum fun v _ => ?_
    obtain ⟨i,hi⟩ := (peaks.exit v).2
    exact hi.symm.trans_le ((exitPorts hx v).mean_le fun j => T.short hd H.nonneg v j i)
  have hg := sum_le_sum (s := R) fun v _ => peaks.entry_bound T hd H.nonneg v
  obtain ⟨P,hP⟩ := ReturnPlan.table_choice C peaks T hd H.nonneg (show (1:ℚ) ≤ 3 by norm_num)
  obtain ⟨Q,hQ⟩ := ReturnPlan.joined_choice C hr H peaks hd T pair
  obtain ⟨ys,hy,hcost⟩ := PathRounding.apply (Fractional.round (fractional_double c s t))
    C d T (ReturnPlan.better C Y d 3 P Q) H pair hr hd
  rw [show (4:ℚ) - 1 = 3 by norm_num,ReturnPlan.better_saving] at hcost
  have bound : walkCost c.cost s ys t ≤ 19 / 2 * ((∑ A, Y A) - (π t - π s)) := by
    refine first_estimate (D := ∑ v ∈ R, T.diameter v) ?_ ?_ (pair.lower H) (pair.covered H.nonneg)
    · linarith only [hf,hg,hP,hcost,le_max_left (P.saving C Y d 3) (Q.saving C Y d 3)]
    · linarith only [hf,hg,hQ,hcost,le_max_right (P.saving C Y d 3) (Q.saving C Y d 3)]
  rw [path_value H] at bound
  exact ⟨ys,hy,fun u hu => by linarith only [bound,opt u hu]⟩

end ATSP.Path.Rooted
