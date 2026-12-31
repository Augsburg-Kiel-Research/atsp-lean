/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Initial
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From a single improvement to the prescribed-path guarantee

The initial ordering has cost at most n−1 times that of the comparison
path. An explicit log₂ n + 2 calls to the improvement procedure suffice.
The proof never divides by the comparison cost, including at zero.
-/

@[expose] public section
namespace ATSP.Reduction

open Cslib.Algorithms.Lean.TSP

def delta (α ε : ℚ) := ε/(4*(α+1))

def rounds (n : ℕ) := n.log2+2

variable {α ε : ℚ}

theorem delta_bounds (ha : 1 ≤ α) (he : 0 < ε) (hu : ε ≤ 1) :
    0 < delta α ε ∧ delta α ε ≤ ε/2 ∧ delta α ε ≤ 1/2 ∧
    delta α ε * (1+α+ε/2) ≤ ε/2 := by
  have hd : 0 < 4*(α+1) := by linarith
  have hp := div_pos he hd
  have k : delta α ε * (4*(α+1)) = ε := div_mul_cancel₀ _ hd.ne'
  have hl : delta α ε ≤ ε/2 := by
    have := mul_le_mul_of_nonneg_left (show 2 ≤ 4*(α+1) by linarith)
      (show 0 ≤ delta α ε from hp.le)
    linarith only [this,k]
  refine ⟨hp,hl,by linarith,?_⟩
  have := mul_le_mul_of_nonneg_left (show 1+α+ε/2 ≤ 4*(α+1)/2 by linarith)
    (show 0 ≤ delta α ε from hp.le)
  linarith only [this,k]

theorem decay (n : ℕ) (ha : 1 ≤ α) (he : 0 < ε) (hu : ε ≤ 1) :
    n * delta α ε ^ rounds n ≤ ε/2 := by
  obtain ⟨hp,hl,hh,_⟩ := delta_bounds ha he hu
  have hn : (n:ℚ) < 2 ^ (n.log2+1) := by exact_mod_cast Nat.lt_log2_self
  have hpow : (0:ℚ) < 2 ^ (n.log2+1) := pow_pos (by norm_num) _
  have bound : n * delta α ε ^ (n.log2+1) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh _) (Nat.cast_nonneg _))
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact (div_le_one hpow).mpr hn.le
  rw [rounds,pow_succ,← mul_assoc]
  exact (mul_le_of_le_one_left hp.le bound).trans hl

variable {V : Type*} (c : DirectedMetric V) (s t : V)

/-- The input contract for the step of Lemma 10. -/
def Improves (α δ : ℚ) (step : List V → List V) : Prop :=
  ∀ xs, Hamiltonian s t xs → Hamiltonian s t (step xs) ∧
  ∀ ys, Hamiltonian s t ys → walkCost c.cost s (step xs) t ≤
    α*walkCost c.cost s ys t + δ*(walkCost c.cost s ys t + walkCost c.cost s xs t)

variable [Fintype V] [DecidableEq V]

def run (step : List V → List V) (enumeration : List V) :=
  step^[rounds (Fintype.card V)] (initial c s t enumeration)

theorem run_spec (hs : s ≠ t) (ha : 1 ≤ α) (he : 0 < ε) (hu : ε ≤ 1)
    {step : List V → List V} (h : Improves c s t α (delta α ε) step)
    {xs : List V} (hx : Spans s t xs) :
    Hamiltonian s t (run c s t step xs) ∧
      ∀ ys, Hamiltonian s t ys → walkCost c.cost s (run c s t step xs) t ≤
        (α+ε) * walkCost c.cost s ys t := by
  let path (k : ℕ) := step^[k] (initial c s t xs)
  have valid (k : ℕ) : Hamiltonian s t (path k) := by
    induction k with
    | zero => exact initial_hamiltonian c hx
    | succ k ih =>
      unfold path
      rw [Function.iterate_succ_apply']
      exact (h _ ih).1
  let n := Fintype.card V
  refine ⟨valid _,?_⟩
  intro ys hy
  let D := walkCost c.cost s ys t
  have hn : 0 ≤ D := (c.nonneg s t).trans (shortcut_cost c (List.nil_sublist _) _ _)
  obtain ⟨hp,_,_,ht⟩ := delta_bounds ha he hu
  have estimate (k : ℕ) :
      walkCost c.cost s (path k) t ≤ (α+ε/2+n*delta α ε^k)*D := by
    induction k with
    | zero =>
      apply le_trans (initial_cost c hs hx hy.1)
      apply mul_le_mul_of_nonneg_right _ hn
      rw [pow_zero,mul_one]
      unfold n
      linarith
    | succ k ih =>
      rw [show path k.succ = step (path k) from Function.iterate_succ_apply' _ _ _]
      apply le_trans ((h _ (valid k)).2 ys hy)
      change α*D + delta α ε*(D+walkCost c.cost s (path k) t) ≤ _
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left ih hp.le,mul_le_mul_of_nonneg_right ht hn]
  exact (estimate (rounds n)).trans (mul_le_mul_of_nonneg_right
    (by linarith only [decay n ha he hu]) hn)

theorem path_factor (hs : s ≠ t) {step : List V → List V}
    (h : Improves c s t (5664071/1000000) (delta (5664071/1000000) (1/1000000)) step)
    {xs : List V} (hx : Spans s t xs) :
    Hamiltonian s t (run c s t step xs) ∧
      ∀ ys, Hamiltonian s t ys → walkCost c.cost s (run c s t step xs) t ≤
        5664072/1000000 * walkCost c.cost s ys t := by
  simpa only [show (5664071:ℚ)/1000000 + 1/1000000 = 5664072/1000000 by norm_num] using
    run_spec c s t hs (by norm_num) (by norm_num) (by norm_num) h hx

end ATSP.Reduction
