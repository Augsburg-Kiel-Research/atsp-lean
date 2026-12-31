/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnSolve
public import ATSP.Real.Transfer
public import ATSP.Reduction.Algorithm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The LP comparison and two improvement calls

The initial path is computed directly from the ordered metric. Two calls
to the improvement routine with a subset tour solver preserve its LP
guarantee while securing the comparison to all spanning paths.
-/

set_option synthInstance.maxSize 8192
@[expose] public section
namespace ATSP.Runtime
open Cslib.Algorithms.Lean.TSP

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {ε : ℚ}
    {c : DirectedMetric V} {n : ℕ}

theorem Return.real_ratio {l : List V} (h : Path.Ratio c s t l)
    (x : V × V → ℝ) (hx : RealLP.PathFeasible s t x) :
    ((walkCost c.cost s l t : ℚ) : ℝ) ≤ 8.995130 * RealLP.price c x := by
  obtain ⟨z,hz,hp⟩ := hx.rational c
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8.995130))
  have h' := (Rat.cast_le (K := ℝ)).mpr (h z hz)
  norm_num at h' ⊢
  exact h'

def numberedSharpPath (c : DirectedMetric (Fin n)) (s t : Fin n) :=
  if h : s ≠ t then Return.solve c h else []

theorem numberedSharpPath_spec {s t : Fin n} (c : DirectedMetric (Fin n)) (hst : s ≠ t) :
    let l := numberedSharpPath c s t
    Hamiltonian s t l ∧ Path.Ratio c s t l ∧
      ∀ x, RealLP.PathFeasible s t x →
        ((walkCost c.cost s l t : ℚ) : ℝ) ≤ 8.995130 * RealLP.price c x := by
  simp only [numberedSharpPath,dite_eq_left hst]
  obtain ⟨hh,h⟩ := Return.solve_spec c hst
  exact ⟨hh,h,Return.real_ratio h⟩

namespace Return
variable [BoxLP.Order V]

def joint (c : DirectedMetric V) (parts : Reduction.Solver V) (s t : V) (ε : ℚ) :=
  if h : s ≠ t then
    let step := Reduction.improve c (Reduction.embed parts) 5.664071 (Path.tolerance ε) s t
    Path.improveTwice c s t step (solve c h)
  else []

theorem joint_spec {parts : Reduction.Solver V} (hst : s ≠ t) (he : 0 < ε)
    (hparts : Reduction.SubtourLP c (5664071/1000000) parts) :
    let l := joint c parts s t ε
    Reduction.Guarantee c s t (5664071/1000000 + ε) l ∧ Path.Ratio c s t l ∧
      ∀ x, RealLP.PathFeasible s t x →
        ((walkCost c.cost s l t : ℚ) : ℝ) ≤ 8.995130 * RealLP.price c x := by
  rw [show (5664071:ℚ)/1000000 = 5.664071 by norm_num] at hparts ⊢
  have ht : 0 < Path.tolerance ε := div_pos he (by linarith)
  have hstep := Reduction.lemma_ten (s := s) (t := t) (by norm_num : (1:ℚ) ≤ 5.664071)
    ht (hparts.oracle (by norm_num))
  obtain ⟨ha,hr⟩ := solve_spec c hst
  obtain ⟨hh,hp,hc⟩ := Path.improveTwice_spec hst he hstep ha hr
  simp only [joint,dite_eq_left hst]
  refine ⟨⟨hh,fun l hl => ?_⟩,hp,real_ratio hp⟩
  obtain ⟨ham,le⟩ := shortcut_spec c hl
  exact (hc _ ham).trans (mul_le_mul_of_nonneg_left le (by linarith))

end Return
end ATSP.Runtime
