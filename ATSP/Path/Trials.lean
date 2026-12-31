/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.MedianLoss
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Local backward choice and range estimates (Appendix I.2–3)

Fix the next component's end. Its already determined contribution, net of
the allowance, is the function l. All trial columns use this same context.
-/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V F : Type*} [Fintype F]

def score (Q : Ports V F) (d : DirectedMetric V) (l b : F → ℚ) (h : V → ℚ)
    (K G : ℚ) (j : F) (v : V) :=
  K * d.cost (Q.loc j) v + (K + 1) * (h (Q.loc j) + h v) -
    medianCost Q (trial Q d l j) (b j) - G

structure Trials (Q : Ports V F) (d : DirectedMetric V) (l : F → ℚ)
    (h : V → ℚ) (K G : ℚ) where
  b : F → ℚ
  portions : F → F → ℚ
  label : F
  stop : V
  medians : Medians Q d l b
  sorted : ∀ j, SortedPortions Q (trial Q d l j) (b j) (portions j)
  best : ∀ j v, score Q d l b h K G j v ≤ score Q d l b h K G label stop

variable {Q : Ports V F} {d : DirectedMetric V} {l : F → ℚ}
variable {h : V → ℚ} {K G D T : ℚ}

theorem trials_exist [Fintype V] (Q : Ports V F) (d : DirectedMetric V)
    (l : F → ℚ) (h : V → ℚ) (K G : ℚ) :
    Nonempty (Trials Q d l h K G) := by
  choose b hb using fun j => median_exists Q (trial Q d l j)
  choose y hy using fun j => (hb j).fill
  obtain ⟨i⟩ := Q.nonempty
  obtain ⟨⟨j,v⟩,_,best⟩ := exists_max_image univ
    (fun p : F × V => score Q d l b h K G p.1 p.2) ⟨(i,Q.loc i),mem_univ _⟩
  exact ⟨b,y,j,v,hb,hy,fun k u => best (k,u) (mem_univ _)⟩

namespace Trials

variable (A : Trials Q d l h K G)

def saving := score Q d l A.b h K G A.label A.stop

def height (j : F) := A.b j + h (Q.loc j)

/-- Actual optimized payment for the selected trial. -/
theorem payment :
    A.saving = K * d.cost (Q.loc A.label) A.stop + (K + 1) * (h (Q.loc A.label) + h A.stop) -
      (∑ j, A.portions A.label j * (d.cost (Q.loc j) (Q.loc A.label) + l j)) - G := by
  rw [saving,score,← (A.sorted A.label).cost.1]; rfl

/-- Component version of (36), valid for every test vertex. -/
theorem average (hk : 0 ≤ K) (hn : ∀ i, 0 ≤ h i) (v : V) :
    K * Q.mean (fun u => d.cost u v) - G - A.saving ≤ trialMean Q d l A.b := by
  have he (j) : K * d.cost (Q.loc j) v -
      medianCost Q (trial Q d l j) (A.b j) - G ≤ A.saving := by
    refine le_trans ?_ (A.best j v)
    unfold score
    linarith [mul_nonneg (show 0 ≤ K + 1 by linarith) (add_nonneg (hn (Q.loc j)) (hn v))]
  have hs := Q.law.mean_le he
  rw [Ports.sub,Ports.const,Ports.sub,Ports.mul] at hs
  change K * Q.mean (fun u => d.cost u v) - trialMean Q d l A.b - G ≤ _ at hs
  linarith

theorem height_le (hn : ∀ i, 0 ≤ h i)
    (hd : ∀ i j, d.cost i j + h i + h j ≤ D) (hl : ∀ j, l j ≤ T) (j : F) :
    A.height j ≤ D + T := by
  obtain ⟨i,hi⟩ := (A.medians j).attained
  unfold height
  unfold trial at hi
  linarith [hd (Q.loc i) (Q.loc j),hn (Q.loc i),hl i]

theorem paid_le (j : F) : medianCost Q (trial Q d l j) (A.b j) ≤ A.b j := by
  unfold medianCost
  exact sub_le_self _ (mul_nonneg (by decide)
    (Q.law.le_mean fun i => le_max_left _ _))

/-- The second inequality of (38) before summing. The two labels need
not be distinct, which covers constant medians and terminal ports. -/
theorem range_le (hk : 0 ≤ K) (hn : ∀ i, 0 ≤ h i) (j k : F) :
    (K + 1) * (A.height k - A.height j) ≤ A.saving + G + A.height k := by
  have hs : score Q d l A.b h K G j (Q.loc k) ≤ A.saving := A.best _ _
  have he := mul_le_mul_of_nonneg_left (A.medians.shift j k) hk
  unfold score at hs
  unfold height
  linarith [A.paid_le j,hn (Q.loc j),hn (Q.loc k),mul_nonneg hk (hn (Q.loc j))]

end Trials
end ATSP.Path
