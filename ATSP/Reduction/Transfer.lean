/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Truncate
public import ATSP.Reduction.LayerSize
import Mathlib.Tactic.NormNum

/-!
# Lemma 10 and Theorem 2

The complete reduction takes a tour oracle on vertex subsets. All searches
depend only on the explicit input, the approximation factors and the oracle.
A comparison path occurs only in proofs of guarantees.
-/

@[expose] public section
namespace ATSP.Reduction

open Cslib.Algorithms.Lean.TSP

def parameter (α δ : ℚ) := max 4 ⌈4*(α+1)/δ⌉₊

theorem parameter_spec {α δ : ℚ} (hd : 0 < δ) :
    4 ≤ parameter α δ ∧ 4*(α+1) ≤ δ*parameter α δ := by
  refine ⟨le_max_left _ _,?_⟩
  rw [mul_comm δ,← div_le_iff₀ hd]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

variable {V : Type*} [DecidableEq V] [Fintype V]

def improve (c : DirectedMetric V) (solve : Finset V → V → List V)
    (α δ : ℚ) (s t : V) :=
  step c solve (limited (parameter α δ) (Fintype.card V+2)) s t

def path (c : DirectedMetric V) (solve : Finset V → V → List V)
    (α ε : ℚ) (s t : V) :=
  run c s t (improve c solve α (delta α ε) s t)

variable {c : DirectedMetric V} {s t : V} {solve : Finset V → V → List V} {α ε δ : ℚ}

theorem lemma_ten (ha : 1 ≤ α) (hd : 0 < δ) (ho : TourOracle c α solve) :
    Improves c s t α δ (improve c solve α δ s t) := by
  obtain ⟨hl,hu⟩ := parameter_spec (α := α) hd
  exact step_improves ha ho (lemma_twelve c s t hl hd hu).truncate

theorem theorem_two (hs : s ≠ t) (ha : 1 ≤ α) (he : 0 < ε) (hu : ε ≤ 1)
    (ho : TourOracle c α solve) {xs : List V} (hx : Spans s t xs) :
    Hamiltonian s t (path c solve α ε s t xs) ∧
    ∀ ys, Hamiltonian s t ys → walkCost c.cost s (path c solve α ε s t xs) t ≤
      (α+ε)*walkCost c.cost s ys t :=
  run_spec c s t hs ha he hu (lemma_ten ha (delta_bounds ha he hu).1 ho) hx

theorem prescribed_path_factor (hs : s ≠ t) (ho : TourOracle c (5664071/1000000) solve)
    {xs : List V} (hx : Spans s t xs) :
    Hamiltonian s t (path c solve (5664071/1000000) (1/1000000) s t xs) ∧
    ∀ ys, Hamiltonian s t ys →
      walkCost c.cost s (path c solve (5664071/1000000) (1/1000000) s t xs) t ≤
        5664072/1000000 * walkCost c.cost s ys t := by
  simpa only [show (5664071:ℚ)/1000000 + 1/1000000 = 5664072/1000000 by norm_num] using
    theorem_two (ε := 1/1000000) hs (by norm_num) (by norm_num) (by norm_num) ho hx

end ATSP.Reduction
