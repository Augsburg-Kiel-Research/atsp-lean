/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Priced
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # A single rational endpoint for the whole schedule

The affine bounds include the physical circulation, each gate and all
selected arm charges. They use the actual orientation of the trial.
No numerical hypotheses beyond the row certificates enter the selection.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V} {F : Control f S}

def total (P : ℚ) (g : Fin n → Lines) : Lines := fun Q o =>
  (∑ i, (g i Q o).1,P + ∑ i, (g i Q o).2)

theorem total_cost (P : ℚ) (g : Fin n → Lines) (Q : Finset ℚ) (p : Scale.Test) (o : Bool) :
    evaluate (total P g) Q p o = p.1*P + ∑ i, evaluate (g i) Q p o := by
  simp only [evaluate,total,mul_add,mul_sum,sum_add_distrib]
  ring

theorem total_value (P : ℚ) (g : Fin n → Lines) (Q : Finset ℚ) (σ : ℝ) (o : Bool) :
    Scale.value (lift (total P g)) Q σ o =
      σ*P + ∑ i, Scale.value (lift (g i)) Q σ o := by
  simp only [Scale.value,Scale.linear,lift,total,Rat.cast_add,Rat.cast_sum,
    mul_add,mul_sum,sum_add_distrib]
  ring

theorem select (h : System 0 (arcCost c) x Y π) (stable : Stable F)
    {g : Fin n → Lines} (hg : ∀ i, Priced F i (g i)) {P : ℚ} (hp : 0 ≤ P) :
    ∃ p ∈ Scale.tests (thresholds F), ∃ o,
      p.1*P + ∑ i, evaluate (g i) (thresholds F) p o ≤
      207907096/100000000 * P + (717/200 + 4/100000000)*((∑ R, Y R) - paid Y S) := by
  obtain ⟨D⟩ := Scale.certified (Scale.cuts (thresholds F))
  have cov : (∑ i, ((f i).A:ℝ)) = (((∑ R, Y R) - paid Y S : ℚ) : ℝ) := by
    rw [← F.schedule.identity,Rat.cast_sum]
  obtain ⟨p,hp',o,le⟩ := D.choose univ (fun i => Scale.value (lift (g i)) (thresholds F))
    (fun i => ((f i).A:ℝ)) P _ (lift (total P g)) (by exact_mod_cast hp) cov.le
    (fun i _ => (hg i).mean D h stable)
    (fun σ _ _ o => (total_value P g (thresholds F) σ o).le)
  refine ⟨p,hp',o,?_⟩
  rw [← total_cost,← Rat.cast_le (K := ℝ),evaluate_cast]
  simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using le

theorem endpoint (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x)
    (hex : ∀ s ∈ Scales.rows, Table.Excluded s) (hs : S.Nonempty) :
    ∃ (n : ℕ) (f : Fin n → Node x Y) (F : Control f S) (g : Fin n → Lines),
      Stable F ∧ (∀ i, Priced F i (g i)) ∧
      ∃ p ∈ Scale.tests (thresholds F), ∃ o,
        p.1 * (∑ R, Y R) + ∑ i, evaluate (g i) (thresholds F) p o ≤
          5664071/1000000 * (∑ R, Y R) := by
  obtain ⟨n,f,F,stable,choices,_,_⟩ := schedule h hx hex hs
  choose g hg using fun i => exists_priced (F := F) (i := i) (choices i)
  have nn : 0 ≤ ∑ R, Y R := sum_nonneg fun _ _ => h.nonneg _
  obtain ⟨p,hp,o,le⟩ := select h stable hg nn
  have hn : 0 ≤ paid Y S := Cover.Marks.covered_nonneg h.nonneg _ _
  exact ⟨n,f,F,g,stable,hg,p,hp,o,by linarith only [le,hn,nn]⟩

end ATSP.Local
