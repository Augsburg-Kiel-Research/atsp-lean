/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.LPOracle
public import ATSP.Reduction.Complexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Theorem 2 with explicit inputs

The input enumeration can contain repeated vertices. For a cost matrix on
`Fin n` use the identity enumeration. The output list stores just the
interior vertices. The algorithm starts by orienting the input enumeration
and allows every positive rational tolerance.
-/

@[expose] public section
namespace ATSP.Reduction
open Cslib.Algorithms.Lean.TSP

variable {V : Type*} {n : ℕ}

def Guarantee (c : DirectedMetric V) (s t : V) (ρ : ℚ) (xs : List V) : Prop :=
  Hamiltonian s t xs ∧
  ∀ ys, Spans s t ys → walkCost c.cost s xs t ≤ ρ*walkCost c.cost s ys t

abbrev Solver (V : Type*) := (U : Finset V) → U → List U

def SubtourLP (c : DirectedMetric V) (α : ℚ) (solve : Solver V) [DecidableEq V] : Prop :=
  ∀ U : Finset V, ∀ s : U, Hamiltonian s s (solve U s) ∧
    ∀ x, TourFeasible x → walkCost (onPart c U).cost s (solve U s) s ≤
      α * price (onPart c U).cost x

variable {s t : V} {c : DirectedMetric V} {α ε : ℚ} {solve : Solver V} {v : Fin n → V}

theorem indexed_spans (hv : Function.Surjective v) : Spans s t (List.ofFn v) := by
  intro i _ _
  exact List.mem_ofFn.mpr (hv i)

variable [DecidableEq V]

theorem SubtourLP.oracle (h : SubtourLP c α solve) (ha : 1 ≤ α) : TourOracle c α (embed solve) :=
  oracle_of_lp (le_trans zero_le_one ha) h

def tolerance (ε : ℚ) := min ε 1

theorem tolerance_bounds (he : 0 < ε) :
    0 < tolerance ε ∧ tolerance ε ≤ 1 ∧ tolerance ε ≤ ε :=
  ⟨lt_min he zero_lt_one,min_le_right _ _,min_le_left _ _⟩

theorem guarantee_of_hamiltonian {xs : List V} (ha : 1 ≤ α) (he : 0 < ε)
    (h : Hamiltonian s t xs ∧ ∀ ys, Hamiltonian s t ys →
      walkCost c.cost s xs t ≤ (α+tolerance ε)*walkCost c.cost s ys t) :
    Guarantee c s t (α+ε) xs := by
  obtain ⟨hp,_,hl⟩ := tolerance_bounds he
  refine ⟨h.1,fun ys hy => ?_⟩
  obtain ⟨hh,hc⟩ := shortcut_spec c hy
  have hn : 0 ≤ walkCost c.cost s ys t :=
    (c.nonneg _ _).trans (shortcut_cost c (List.nil_sublist _) _ _)
  exact (h.2 _ hh).trans ((mul_le_mul_of_nonneg_left hc (by linarith)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hl _) hn))

variable [Fintype V]

def algorithm (c : DirectedMetric V) (solve : Solver V) (α ε : ℚ)
    (s t : V) (v : Fin n → V) : List V :=
  path c (embed solve) α (tolerance ε) s t (List.ofFn v)

theorem algorithm_spec (hs : s ≠ t) (ha : 1 ≤ α) (he : 0 < ε)
    (ho : TourOracle c α (embed solve)) (hv : Function.Surjective v) :
    Guarantee c s t (α+ε) (algorithm c solve α ε s t v) :=
  guarantee_of_hamiltonian ha he
    (theorem_two hs ha (tolerance_bounds he).1 (tolerance_bounds he).2.1 ho (indexed_spans hv))

theorem algorithm_of_lp (hs : s ≠ t) (ha : 1 ≤ α) (he : 0 < ε)
    (ho : SubtourLP c α solve) (hv : Function.Surjective v) :
    Guarantee c s t (α+ε) (algorithm c solve α ε s t v) :=
  algorithm_spec hs ha he (ho.oracle ha) hv

theorem algorithm_of_tours (hs : s ≠ t) (ha : 1 ≤ α) (he : 0 < ε)
    (ho : Subtour c α solve) (hv : Function.Surjective v) :
    Guarantee c s t (α+ε) (algorithm c solve α ε s t v) :=
  algorithm_spec hs ha he (ho.oracle (le_trans zero_le_one ha)) hv

def indexedPath (c : DirectedMetric (Fin n)) (solve : Solver (Fin n)) (α ε : ℚ)
    (s t : Fin n) : List (Fin n) :=
  algorithm c solve α ε s t (id : Fin n → Fin n)

theorem indexed_spec {s t : Fin n} {c : DirectedMetric (Fin n)} {solve : Solver (Fin n)}
    (hs : s ≠ t) (ha : 1 ≤ α) (he : 0 < ε) (ho : SubtourLP c α solve) :
    Guarantee c s t (α+ε) (indexedPath c solve α ε s t) :=
  algorithm_of_lp hs ha he ho Function.surjective_id

theorem indexed_factor {s t : Fin n} {c : DirectedMetric (Fin n)} {solve : Solver (Fin n)}
    (hs : s ≠ t) (ho : SubtourLP c 5.664071 solve) :
    Guarantee c s t 5.664072 (indexedPath c solve 5.664071 0.000001 s t) := by
  simpa only [show (5.664071:ℚ)+0.000001 = 5.664072 by norm_num] using
    indexed_spec (ε := 0.000001) hs (by norm_num) (by norm_num) ho

end ATSP.Reduction
