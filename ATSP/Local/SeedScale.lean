/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Selection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The two coefficients in equation (22)

Keep the exact first moment bound of the regenerated distribution.
The ordinary-node estimate needs one copy of the trimming allowance.
The first potentially low nodes need none. No rounding of either
coefficient is needed for the seed comparison.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V} {F : Control f S} {i : Fin n}

theorem Priced.precise {g : Lines} (hg : Priced F i g)
    (D : Scale.Distribution (Scale.cuts (thresholds F)) Scales.rows)
    (h : System 0 (arcCost c) x Y π) (stable : Stable F) :
    Scale.expectation D.law (Scale.value (lift g) (thresholds F)) ≤
      (Scale.allowance + Scale.eps) * (f i).A := by
  have hn : (0:ℝ) ≤ (f i).A := by
    rw [Rat.cast_nonneg]
    exact sum_nonneg fun R _ =>
      mul_nonneg (residual_nonneg h.nonneg _ R) (hit_nonneg _ _ _)
  have he : 0 ≤ Scale.eps := by unfold Scale.eps; norm_num
  cases hg with
  | regular L hd ho =>
    exact usual_mean F i D h stable hd ho
  | forward _ a hi _ hl =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show Scale.allowance ≤ Scale.allowance + Scale.eps by linarith) hn)
    rw [Node.A,hi,hl]
    exact a.cost_bound D (cut F i false) (f i).block h
  | backward _ a _ _ hl =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show Scale.allowance ≤ Scale.allowance + Scale.eps by linarith) hn)
    rw [flip_mean]
    have eq : (f i).A = coverage (residual Y (f i).prior) a.H.start a.H.trail := by
      simp only [Node.A,coverage,hit,hl,List.toFinset_reverse]
    rw [eq]
    exact a.cost_bound D (cut F i true) (reverse_block (f i).block) (reverse_system h F.feasible)

theorem seed_trial (h : System 0 (arcCost c) x Y π) (stable : Stable F)
    {g : Fin n → Lines} (hg : ∀ i, Priced F i (g i)) {P : ℚ} (hp : 0 ≤ P) :
    ∃ p ∈ Scale.tests (thresholds F), ∃ o,
      ((p.1*P + ∑ i, evaluate (g i) (thresholds F) p o : ℚ) : ℝ) ≤
        Scale.meanBound Scales.rows * P +
          (Scale.allowance + Scale.eps) * (((∑ R, Y R) - paid Y S : ℚ) : ℝ) := by
  obtain ⟨D⟩ := Scale.certified (Scale.cuts (thresholds F))
  have cov : (∑ i, ((f i).A:ℝ)) = (((∑ R, Y R) - paid Y S : ℚ) : ℝ) := by
    rw [← F.schedule.identity,Rat.cast_sum]
  obtain ⟨p,hp',o,le⟩ := D.exists_test (lift (total P g))
  have sum := D.sum_charges univ (fun i => Scale.value (lift (g i)) (thresholds F))
    (fun i => ((f i).A:ℝ)) P (Scale.allowance + Scale.eps) (lift (total P g))
    (by exact_mod_cast hp) (fun i _ => (hg i).precise D h stable)
    (fun σ _ _ o => (total_value P g (thresholds F) σ o).le)
  refine ⟨p,hp',o,?_⟩
  rw [← total_cost,evaluate_cast,← cov]
  exact le.trans sum

theorem seed_selection (hex : ∀ a ∈ Scales.rows, Table.Excluded a)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (hs : S.Nonempty)
    {P : ℚ} (hp : 0 ≤ P) :
    ∃ σ b : ℚ, (Rooted.Selected x Y S σ b ∨ Rooted.Selected (rev x) Y S σ b) ∧
      ((σ * P + b : ℚ) : ℝ) ≤ Scale.meanBound Scales.rows * P +
        (Scale.allowance + Scale.eps) * (((∑ R, Y R) - paid Y S : ℚ) : ℝ) := by
  obtain ⟨n,f,F,stable,choices,_,_⟩ := schedule h hx hex hs
  choose g hg using fun i => exists_priced (F := F) (i := i) (choices i)
  obtain ⟨q,hq,o,le⟩ := seed_trial h stable hg hp
  exact ⟨_,_,price_orientation h hg hq o,le⟩

end ATSP.Local
