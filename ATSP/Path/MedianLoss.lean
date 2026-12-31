/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.FourDraws
public import ATSP.Path.Distances
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The loss at the first index and the local median estimate (Lemma 19) -/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V E F : Type*} [Fintype F] [Fintype E]

theorem loss_add (Q : Ports V F) (a b : V → ℚ) :
    loss Q (fun i => a i + b i) ≤ loss Q a + loss Q b := by
  have he (f : V → ℚ) (i j k : V) :
      f i ≤ highestOfThree f i j k ∧ f j ≤ highestOfThree f i j k ∧ f k ≤ highestOfThree f i j k :=
    ⟨le_max_left _ _,le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩
  have hm (i j k) : highestOfThree (fun u => a u + b u) i j k ≤
      highestOfThree a i j k + highestOfThree b i j k := by
    obtain ⟨a₁,a₂,a₃⟩ := he a i j k
    obtain ⟨b₁,b₂,b₃⟩ := he b i j k
    exact max_le (add_le_add a₁ b₁) (max_le (add_le_add a₂ b₂) (add_le_add a₃ b₃))
  have hs := Q.triple_mono hm
  rw [Ports.triple_add] at hs
  unfold loss
  rw [Ports.add]
  linarith

def trial (Q : Ports V F) (d : DirectedMetric V) (l : F → ℚ) (k j : F) :=
  d.cost (Q.loc j) (Q.loc k) + l j

def Medians (Q : Ports V F) (d : DirectedMetric V) (l b : F → ℚ) : Prop :=
  ∀ k, Median Q (trial Q d l k) (b k)

def discounts (Q : Ports V F) (d : DirectedMetric V) (l b : F → ℚ) (j k : F) :=
  max 0 (b k - trial Q d l k j)

def residual (l b : F → ℚ) (j : F) := max 0 (b j - l j)

def trialMean (Q : Ports V F) (d : DirectedMetric V) (l b : F → ℚ) :=
  Q.law.mean fun k => medianCost Q (trial Q d l k) (b k)

variable {Q : Ports V F} {d : DirectedMetric V} {l b : F → ℚ}

theorem Medians.shift (h : Medians Q d l b) (j k : F) :
    b k ≤ b j + d.cost (Q.loc j) (Q.loc k) := by
  apply (h k).shift_le (h j)
  intro i
  unfold trial
  linarith [d.triangle (Q.loc i) (Q.loc j) (Q.loc k)]

theorem Medians.rows (h : Medians Q d l b) :
    Rows (residual l b) (discounts Q d l b) := by
  refine ⟨fun _ _ => le_max_left _ _,fun i j => ?_⟩
  apply max_le_max le_rfl
  unfold trial
  linarith [h.shift i j]

/-- Equation (40), including the possibility of a negative raw residual. -/
theorem Medians.cost (h : Medians Q d l b) (ψ : V → ℚ) (j k : F) :
    residual l b j - discounts Q d l b j k + (b k + ψ (Q.loc k)) -
      (b j + ψ (Q.loc j)) ≤ d.cost (Q.loc j) (Q.loc k) + ψ (Q.loc k) - ψ (Q.loc j) := by
  unfold residual discounts trial
  rcases le_total 0 (b j - l j) with hj|hj
  · rw [max_eq_right hj]
    linarith [le_max_right 0 (b k - (d.cost (Q.loc j) (Q.loc k) + l j))]
  · rw [max_eq_left hj]
    linarith [h.shift j k,le_max_left 0 (b k - (d.cost (Q.loc j) (Q.loc k) + l j))]

theorem trialMean_eq (Q : Ports V F) (d : DirectedMetric V) (l b : F → ℚ) :
    trialMean Q d l b = Q.law.mean b -
      2 * Q.law.mean (fun i => Q.law.mean (discounts Q d l b i)) := by
  rw [Q.law.comm (discounts Q d l b)]
  simp only [trialMean,medianCost,Ports.sub,Ports.mul,discounts]

theorem first_loss (Q : Ports V F) (b : F → ℚ) (ψ h : V → ℚ)
    (hn : ∀ i, 0 ≤ h i) {A B L H : ℚ}
    (hψ : ∀ j, A ≤ ψ (Q.loc j) - h (Q.loc j) ∧ ψ (Q.loc j) - h (Q.loc j) ≤ B)
    (hm : ∀ j, L ≤ b j + h (Q.loc j) ∧ b j + h (Q.loc j) ≤ H) :
    loss Q.law (fun j => b j + ψ (Q.loc j)) ≤
      77 / 200 * (B - A) + 24 / 125 * (H - Q.law.mean b) + 7 / 25 * (H - L) := by
  let f (j : F) := ψ (Q.loc j) - h (Q.loc j)
  let g (j : F) := b j + h (Q.loc j)
  obtain ⟨i⟩ := Q.nonempty
  have hf := maximum_loss Q.law cubic_range (by norm_num) f (fun j => (hψ j).1)
    (fun j => (hψ j).2) ((hψ i).1.trans (hψ i).2)
  have hg := maximum_loss Q.law cubic_median (by norm_num) g (fun j => (hm j).1)
    (fun j => (hm j).2) ((hm i).1.trans (hm i).2)
  have he : (fun j => b j + ψ (Q.loc j)) = fun j => f j + g j := by
    funext j; unfold f g; linarith
  have hb : Q.law.mean b ≤ Q.law.mean g :=
    Q.law.mono fun j => le_add_of_nonneg_right (hn _)
  rw [he]
  refine (loss_add _ f g).trans ?_
  linarith

variable [Fintype V] [DecidableEq V] {x : Amount V} {w c : V → V → ℚ} {ψ : V → ℚ}

/-- Equation (37). The input bounds apply to every supported label.
Zero-mass labels may first be removed from the port law. -/
theorem median_bound (P : Ports V E) (hx : TourFeasible (closed P Q x))
    (hd : Distances x w d) (hc : ∀ i j, 0 ≤ c i j)
    (he : ∀ i j, 0 < x (i,j) → c i j = w i j + ψ j - ψ i)
    (hb : Medians Q d l b) (hl : Q.law.mean l ≤ 0) (h : V → ℚ) (hn : ∀ i, 0 ≤ h i)
    {A B L H : ℚ}
    (hψ : ∀ j, A ≤ ψ (Q.loc j) - h (Q.loc j) ∧ ψ (Q.loc j) - h (Q.loc j) ≤ B)
    (hm : ∀ j, L ≤ b j + h (Q.loc j) ∧ b j + h (Q.loc j) ≤ H) :
    72 / 25 * trialMean Q d l b ≤ price c x +
      77 / 200 * (B - A) + 24 / 125 * H + 7 / 25 * (H - L) := by
  obtain ⟨d',hd',eq⟩ := hd.shift hc he
  let β (j : F) := b j + ψ (Q.loc j)
  have hs := sample_bound P Q hx c d' hd'.arc hb.rows (β := β)
    (fun i j => (hb.cost ψ i j).trans_eq (eq _ _).symm)
  have hr : Q.law.mean b - Q.law.mean l ≤ Q.law.mean (residual l b) := by
    rw [← Ports.sub]
    exact Q.law.mono fun j => le_max_right _ _
  unfold β at hs
  rw [trialMean_eq]
  linarith [first_loss Q b ψ h hn hψ hm]

end ATSP.Path
