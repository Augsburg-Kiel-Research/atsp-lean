/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.LogBound
public import ATSP.Split.Cover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Combining the guarantees in Theorem 1 (Appendix E)

The output order is fixed before a comparison circulation is supplied.
Small instances only require the logarithmic construction. Larger instances
take the cheaper of the two available tours.
-/

@[expose] public section
namespace ATSP.Cover

open Finset Cslib.Algorithms.Lean.TSP

/-- Finite-size improvement to the constant. -/
def improved (n : ℕ) : ℚ := 5664071 / 1000000 - (7755 / 1000) / n

/-- Full coefficient in the finite-size statement. -/
def coefficient (n : ℕ) : ℚ := min (Nat.log 2 n : ℚ) (improved n)

theorem coefficient_le (n : ℕ) : coefficient n ≤ 5664071 / 1000000 := by
  refine (min_le_right _ _).trans (sub_le_self _ ?_)
  exact div_nonneg (by norm_num) (Nat.cast_nonneg _)

theorem small {n : ℕ} (hn : 2 ≤ n) (hs : n < 14) :
    coefficient n = (Nat.log 2 n : ℚ) := by
  unfold coefficient
  apply min_eq_left
  by_cases h : n = 2
  · subst n
    rw [show Nat.log 2 2 = 1 by decide]
    norm_num [improved]
  have h3 : 3 ≤ n := by omega
  have hlog : Nat.log 2 n ≤ 3 :=
    (Nat.log_mono_right (show n ≤ 13 by omega)).trans (by decide)
  have he : (Nat.log 2 n : ℚ) ≤ 3 := by exact_mod_cast hlog
  refine he.trans ?_
  have h3' : (3 : ℚ) ≤ n := by exact_mod_cast h3
  unfold improved
  rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < (n : ℚ))]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unit amounts on all ordered pairs of distinct vertices. -/
def full (V : Type*) [DecidableEq V] : Amount V :=
  fun e => if e.1 = e.2 then 0 else 1

theorem full_feasible (V : Type*) [Fintype V] [DecidableEq V] : TourFeasible (full V) := by
  have nn (e : V × V) : 0 ≤ full V e := by unfold full; split <;> simp
  refine ⟨nn, fun i => by simp [full], fun i => ?_, fun S hs hp => ?_⟩
  · simp [div, full, eq_comm]
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ := sdiff_nonempty.mpr
      (show ¬univ ⊆ S from fun h => hp (Subset.antisymm (subset_univ _) h))
    have hji : j ≠ i := fun e => (mem_sdiff.mp hj).2 (e.symm ▸ hi)
    calc
      1 = full V (j,i) := by simp [full, hji]
      _ ≤ ∑ t ∈ univ \ S, full V (t,i) :=
        single_le_sum (f := fun t => full V (t,i)) (fun _ _ => nn _) hj
      _ ≤ incoming (full V) S :=
        single_le_sum (fun _ _ => sum_nonneg fun _ _ => nn _) hi

/-- The order of quantifiers in the approximation statement. -/
def Guarantee (c : DirectedMetric V) (r : V) (xs : List V) (α : ℚ) : Prop :=
  Hamiltonian r r xs ∧ ∀ x : Amount V, TourFeasible x → walkCost c.cost r xs r ≤ α * price c.cost x

omit [DecidableEq V] in
theorem nonnegative (c : DirectedMetric V) {x : Amount V} (hx : ∀ e, 0 ≤ x e) :
    0 ≤ price c.cost x :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (c.nonneg i j) (hx _)

/-- One logarithmic tour, independently of the comparison point. -/
theorem logarithmic (c : DirectedMetric V) (r : V) :
    ∃ xs, Guarantee c r xs (Nat.log 2 (Fintype.card V)) := by
  have compare (x : Amount V) (hx : TourFeasible x) : CoverBound c (price c.cost x) :=
    exists_cycleCover c hx
  have h := full_feasible V
  obtain ⟨xs, ham, bound⟩ := (compare _ h).uniform (nonnegative _ h.nonneg) r
  exact ⟨xs, ham, fun x hx => bound _ (nonnegative _ hx.nonneg) (compare x hx)⟩

/-- Select the cheaper list using just the metric. Ties favor the first one. -/
def cheaper (c : DirectedMetric V) (r : V) (xs ys : List V) : List V :=
  if walkCost c.cost r xs r ≤ walkCost c.cost r ys r then xs else ys

theorem Guarantee.cheaper {c : DirectedMetric V} {r : V} {xs ys : List V} {α β : ℚ}
    (hx : Guarantee c r xs α) (hy : Guarantee c r ys β) :
    Guarantee c r (Cover.cheaper c r xs ys) (min α β) := by
  unfold Cover.cheaper
  split
  · next h =>
    refine ⟨hx.1, fun x ht => ?_⟩
    rw [min_def]
    split
    · exact hx.2 _ ht
    · exact h.trans (hy.2 _ ht)
  · next h =>
    refine ⟨hy.1, fun x ht => ?_⟩
    rw [min_def]
    split
    · exact (le_of_not_ge h).trans (hx.2 _ ht)
    · exact hy.2 _ ht

theorem small_tour (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V)
    (hs : Fintype.card V < 14) :
    ∃ xs, Guarantee c r xs (coefficient (Fintype.card V)) := by
  rw [small hn hs]
  exact logarithmic c r

/-- The constant-factor construction is needed only for n ≥ 14. -/
theorem combine (c : DirectedMetric V) (r : V) (hn : 2 ≤ Fintype.card V)
    (large : 14 ≤ Fintype.card V → ∃ ys, Guarantee c r ys (improved (Fintype.card V))) :
    ∃ xs, Guarantee c r xs (coefficient (Fintype.card V)) := by
  rcases lt_or_ge (Fintype.card V) 14 with hs | hs
  · exact small_tour c r hn hs
  · obtain ⟨xs, hx⟩ := logarithmic c r
    obtain ⟨ys,hy⟩ := large hs
    exact ⟨_, hx.cheaper hy⟩

end ATSP.Cover
