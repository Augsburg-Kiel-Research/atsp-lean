/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.GateEstimate
public import ATSP.Path.Regular
public import ATSP.Local.Selection
public import ATSP.Local.Endpoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The common rational trial for the sharper path bound -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open Prices Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V} {F : Control f S} {i : Fin n}

theorem priced (D : ShortLaw (Scale.cuts (thresholds F))) (h : System 0 (arcCost c) x Y π)
    (stable : Stable F) (hp : Chosen (f i) (F.lower i) (Clear F i)) :
    ∃ g, GenericPriced F i g ∧ Scale.expectation D.law (Scale.value (lift g) (thresholds F)) ≤
      3807/1000 * (f i).A := by
  rcases hp with ho|⟨hc,⟨a,hi,hj,hl⟩|⟨a,hi,hj,hl⟩⟩
  · obtain ⟨L,hd⟩ := ho.1.farthest
    exact ⟨_,.regular L hd,usual_mean F i D h stable hd ho⟩
  · refine ⟨_,.forward hc a.toGenericDecision hi hj hl,?_⟩
    rw [Node.A,hi,hl]
    exact a.cost_bound D (cut F i false) (f i).block h
  · refine ⟨_,.backward hc a.toGenericDecision hi hj hl,?_⟩
    rw [flip_mean]
    have eq : (f i).A = coverage (Deletion.residual Y (f i).prior) a.H.start a.H.trail := by
      simp only [Node.A,coverage,hit,hl,List.toFinset_reverse]
    rw [eq]
    exact a.cost_bound D (cut F i true) (reverse_block (f i).block) (reverse_system h F.feasible)

theorem selection :
    Rooted.Select V 2.00391259 3.807 := by
  rw [show (2.00391259:ℚ) = 200391259/100000000 by norm_num,
    show (3.807:ℚ) = 3807/1000 by norm_num]
  intro A S x Y π c h hx hs P hP
  obtain ⟨n,f,F,stable,choices,_,_⟩ := schedule h hx hs
  obtain ⟨D⟩ := exists_law (Scale.cuts (thresholds F))
  choose g rates cost using fun i => priced (i := i) D h stable (choices i)
  have he := D.sum_charges univ (fun i => Scale.value (lift (g i)) (thresholds F))
    (fun i => ((f i).A:ℝ)) P (3807/1000) (lift (total P g)) (by exact_mod_cast hP)
    (fun i _ => cost i) (fun σ _ _ o => (total_value P g (thresholds F) σ o).le)
  rw [← Rat.cast_sum,F.schedule.identity] at he
  obtain ⟨q,hq,o,le⟩ := D.exists_test (lift (total P g))
  have ok : q.1*P + ∑ i, evaluate (g i) (thresholds F) q o ≤
      200391259/100000000 * P + 3807/1000 * ((∑ R, Y R) - paid Y S) := by
    rw [← total_cost,← Rat.cast_le (K := ℝ),evaluate_cast]
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using le.trans he
  exact ⟨_,_,winner_spec h rates hq ok⟩

theorem fractional (c : DirectedMetric V) (s t : V) :
    Fractional c s t 2.00391259 3.807 :=
  Rooted.Select.fractional selection

/-- Theorem 3, with the path compared to every feasible rational path circulation. -/
theorem theorem_three (c : DirectedMetric V) {s t : V} (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ Ratio c s t ys :=
  Rooted.path_of_select c hst selection

end ATSP.Path.Short
