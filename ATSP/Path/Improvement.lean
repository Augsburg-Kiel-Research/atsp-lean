/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Conditional
public import ATSP.Reduction.Iteration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two improvement calls in Appendix I.7

The initial path is compared with the LP, and the two improved paths
with every Hamiltonian path. Returning the cheaper of the initial and
the last path gives both guarantees for one and the same output.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Network Cslib.Algorithms.Lean.TSP

variable {V : Type*} [DecidableEq V] {s t : V} {ys : List V}

theorem no_loops (h : (s :: ys).Nodup) (i : V) : visits s ys (i,i) = 0 := by
  induction ys generalizing s with
  | nil => rfl
  | cons j ys ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    have ne : (i,i) ≠ (s,j) := by
      intro he
      have e := Prod.mk.inj he
      exact hn (List.mem_cons.mpr (.inl (e.1.symm.trans e.2)))
    rw [visits,Pi.add_apply,Pi.single_eq_of_ne ne,ih ht,zero_add]

omit [DecidableEq V] in
theorem finish_stop (s t : V) (ys : List V) : finish s (ys ++ [t]) = t := by
  induction ys generalizing s with
  | nil => rfl
  | cons i ys ih => exact ih i

omit [DecidableEq V] in
theorem price_path (c : DirectedMetric V) (s t : V) (ys : List V) :
    charge c.cost s (ys ++ [t]) = walkCost c.cost s ys t := by
  induction ys generalizing s with
  | nil => simp [Network.charge,walkCost]
  | cons i ys ih => exact congrArg (c.cost s i + ·) (ih i)

variable [Fintype V]

theorem cut_visits (s : V) (l : List V) (S : Finset V) :
    incoming (visits s l) S = entries S s l := by
  rw [← incoming_eq]
  induction l generalizing s with
  | nil => simp [visits,entries,Network.charge]
  | cons j l ih =>
    simp only [visits,Pi.add_apply,add_mul,sum_add_distrib,ih,entries_cons]
    simp [Pi.single_apply,ite_mul]

theorem hamiltonian_feasible (hst : s ≠ t) (h : Hamiltonian s t ys) :
    PathFeasible s t (visits s (ys ++ [t])) := by
  refine ⟨hst,(visits_integral _ _).nonneg,no_loops ?_,?_,?_⟩
  · rw [← List.cons_append]
    exact (List.nodup_cons.mpr ⟨h.2.2.1,h.2.1⟩).append (List.nodup_singleton _)
      (by simp [List.disjoint_singleton,hst.symm,h.2.2.2])
  · have hb := visits_boundary s (ys ++ [t])
    rwa [finish_stop] at hb
  · intro S hn hs ht
    obtain ⟨u,hu⟩ := hn
    have hv := h.1 u (fun he => hs (he ▸ hu)) (fun he => ht (he ▸ hu))
    rw [cut_visits]
    suffices ∀ l : List V, u ∈ l → ∀ i, i ∉ S → 1 ≤ entries S i l from
      this _ (List.mem_append_left _ hv) s hs
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro hm i hi
      rw [entries_cons]
      by_cases hj : j ∈ S
      · simpa [enters,hj,hi] using entries_nonneg S j l
      have hp := ih ((List.mem_cons.mp hm).resolve_left (fun e => hj (e ▸ hu))) j hj
      simpa [enters,hj] using hp

def Ratio (c : DirectedMetric V) (s t : V) (ys : List V) :=
  ∀ u, PathFeasible s t u → walkCost c.cost s ys t ≤ 8.995130 * price c.cost u

theorem Ratio.compare {c : DirectedMetric V} (h : Ratio c s t ys) (hst : s ≠ t)
    {zs} (hz : Hamiltonian s t zs) :
    walkCost c.cost s ys t ≤ 8.995130 * walkCost c.cost s zs t := by
  simpa only [visits_cost,price_path] using h _ (hamiltonian_feasible hst hz)

def tolerance (ε : ℚ) := ε / (5.664071 + 1 + 2 * ε)

theorem two_calls {ε D a b d : ℚ} (he : 0 < ε) (hn : 0 ≤ D)
    (ha : a ≤ 8.995130 * D)
    (hb : b ≤ 5.664071 * D + tolerance ε * (D + a))
    (hd : d ≤ 5.664071 * D + tolerance ε * (D + b)) :
    d ≤ (5.664071 + ε) * D := by
  let δ := tolerance ε
  have hp : 0 < δ := div_pos he (by linarith)
  have heq : δ * (5.664071 + 1 + 2 * ε) = ε := div_mul_cancel₀ _ (by linarith)
  have h₁ : D + a ≤ 2 * (5.664071 + 1 + 2 * ε) * D := by
    linarith only [hn,ha,mul_nonneg he.le hn]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₃ : D + b ≤ (5.664071 + 1 + 2 * ε) * D := by
    change b ≤ 5.664071 * D + δ * (D + a) at hb
    linarith only [hb,h₂,congrArg (· * D) heq]
  change d ≤ 5.664071 * D + δ * (D + b) at hd
  linarith only [hd,mul_le_mul_of_nonneg_left h₃ hp.le,congrArg (· * D) heq]

omit [Fintype V] [DecidableEq V] in
def improveTwice (c : DirectedMetric V) (s t : V) (step : List V → List V) (a : List V) :=
  if walkCost c.cost s a t ≤ walkCost c.cost s (step (step a)) t then a else step (step a)

theorem improveTwice_spec {c : DirectedMetric V} (hst : s ≠ t) {ε : ℚ} (he : 0 < ε)
    {step : List V → List V} (h : Reduction.Improves c s t 5.664071 (tolerance ε) step)
    (ha : Hamiltonian s t ys) (hr : Ratio c s t ys) :
    let a := improveTwice c s t step ys
    Hamiltonian s t a ∧ Ratio c s t a ∧ ∀ z, Hamiltonian s t z →
      walkCost c.cost s a t ≤ (5.664071 + ε) * walkCost c.cost s z t := by
  have hb := h ys ha
  have hd := h _ hb.1
  have cost (z) (hz : Hamiltonian s t z) :=
    two_calls he ((c.nonneg s t).trans (shortcut_cost c (List.nil_sublist z) s t))
      (hr.compare hst hz) (hb.2 z hz) (hd.2 z hz)
  dsimp only [improveTwice]
  split
  · next le => exact ⟨ha,hr,fun z hz => le.trans (cost z hz)⟩
  · next gt => exact ⟨hd.1,fun u hu => (le_of_not_ge gt).trans (hr u hu),cost⟩

theorem both_guarantees (c : DirectedMetric V) (hst : s ≠ t)
    (scaled : Fractional c s t 2.00391259 3.807) (double : Fractional c s t 2 4)
    {ε : ℚ} (he : 0 < ε) {step : List V → List V}
    (h : Reduction.Improves c s t 5.664071 (tolerance ε) step) :
    ∃ a, Hamiltonian s t a ∧ Ratio c s t a ∧ ∀ z, Hamiltonian s t z →
      walkCost c.cost s a t ≤ (5.664071 + ε) * walkCost c.cost s z t := by
  obtain ⟨a,ha,hr⟩ := path_of_networks c hst scaled double
  exact ⟨_,improveTwice_spec hst he h ha hr⟩

end ATSP.Path
