/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Ports
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Threshold estimates for a selected portion of the list

Lemma 7 works with either type of port. Each record of an upper half
contains its last value, which is needed again in Appendix D.
-/

@[expose] public section
namespace ATSP.Scale.Ports
open Finset
variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m t r d E g : K} {cap f up lo x y z : ι → K}

theorem Selection.fill (hx : Selection cap m x) (hm : m ≤ t) (ht : t ≤ ∑ i, cap i) :
    ∃ y, Selection cap t y ∧ ∀ i, x i ≤ y i := by
  rcases hm.eq_or_lt with he | hp
  · subst t
    exact ⟨x,hx,fun _ => le_rfl⟩
  have pos : 0 < (∑ i, cap i) - m := sub_pos.mpr (hp.trans_le ht)
  let a := (t-m) / ((∑ i, cap i) - m)
  have nn : 0 ≤ a := div_nonneg (sub_nonneg.mpr hm) pos.le
  have le : a ≤ 1 := (div_le_one pos).mpr (sub_le_sub ht le_rfl)
  let y (i : ι) := x i + a * (cap i - x i)
  have hxy (i : ι) : x i ≤ y i :=
    le_add_of_nonneg_right (mul_nonneg nn (sub_nonneg.mpr (hx.range i).2))
  refine ⟨y,⟨fun i => ⟨(hx.range i).1.trans (hxy i),?_⟩,?_⟩,hxy⟩
  · have hs := mul_le_of_le_one_left (sub_nonneg.mpr (hx.range i).2) le
    unfold y
    linarith
  · unfold y
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,hx.mass]
    unfold a
    rw [div_mul_cancel₀ _ pos.ne']
    ring

theorem Best.dominate (hx : Best cap f t x) (hf : ∀ i, 0 ≤ f i)
    (hy : Selection cap m y) (hm : m ≤ t) : gain f y ≤ gain f x := by
  have ht : t ≤ ∑ i, cap i :=
    hx.mass.symm.le.trans (sum_le_sum (fun i _ => (hx.range i).2))
  obtain ⟨z,hz,hzy⟩ := hy.fill hm ht
  exact le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hzy i) (hf i)))
    (hx.optimal z hz)

structure Half (up f z : ι → K) (r : K) : Prop extends Best up f (1/2) z where
  range_r : 0 ≤ r ∧ r ≤ 1
  saturated : ∀ i, r < f i → z i = up i
  unused : ∀ i, f i < r → z i = 0

theorem half_exists (hc : ∀ i, 0 ≤ up i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (hm : 1/2 ≤ ∑ i, up i) : ∃ z r, Half up f z r := by
  obtain ⟨z,hz,r,θ,⟨i,hi⟩,_,_,he⟩ := exists_best up f hc (by norm_num : (0 : K) < 1/2) hm
  refine ⟨z,r,hz,hi.symm ▸ hf i,fun j hj => ?_,fun j hj => ?_⟩
  · rw [he,ite_eq_left hj]
  · simp [he,hj.not_gt,hj.ne']

namespace Half

theorem nonneg_excess (h : Half up f z r) (i : ι) : 0 ≤ (f i-r)*z i := by
  rcases lt_or_ge (f i) r with hl | hh
  · rw [h.unused i hl,mul_zero]
  · exact mul_nonneg (sub_nonneg.mpr hh) (h.range i).1

theorem threshold (h : Half up f z r) : r ≤ 2 * gain f z := by
  have hs := sum_nonneg (s := univ) (fun i _ => h.nonneg_excess i)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,h.mass] at hs
  unfold gain
  linarith

theorem price (h : Half up f z r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hl : ∀ i, 0 ≤ lo i)
    (hx : Selection (fun i => up i + lo i) m x) :
    gain f x ≤ gain f z + gain f lo*(1-r) + (m - 1/2)*r := by
  have each (i : ι) :
      (f i-r)*x i ≤ (f i-r)*z i + f i*lo i*(1-r) := by
    rcases lt_or_ge r (f i) with hlt | hle
    · have h₁ := mul_le_mul_of_nonneg_left (hx.range i).2 (sub_nonneg.mpr hlt.le)
      have h₂ := mul_le_of_le_one_left h.range_r.1 (hf i).2
      have h₃ := mul_le_mul_of_nonneg_right h₂ (hl i)
      rw [h.saturated i hlt]
      linarith only [h₁,h₃]
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hx.range i).1).trans
        (add_nonneg (h.nonneg_excess i)
          (mul_nonneg (mul_nonneg (hf i).1 (hl i)) (sub_nonneg.mpr h.range_r.2)))
  have hs := sum_le_sum (s := univ) (fun i _ => each i)
  simp only [sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,h.mass,hx.mass] at hs
  unfold gain
  linarith only [hs]

theorem price_bound (h : Half up f z r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hl : ∀ i, 0 ≤ lo i)
    (hx : Selection (fun i => up i + lo i) m x)
    (law : gain f lo = d*g) (hg : 0 ≤ g) (hd : d ≤ E) :
    gain f x ≤ gain f z + E*(g*(1-r)) + (m - 1/2)*r := by
  have cmp := mul_le_mul_of_nonneg_right hd
    (mul_nonneg hg (sub_nonneg.mpr h.range_r.2))
  have p := h.price hf hl hx
  rw [law] at p
  linarith only [p,cmp]

/-- Lemma 7, for any unit maximizer and any selected mass at most one half.
The quantities P and F are twice the half gain and the unit gain. -/
theorem lemma_seven (h : Half up f z r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hl : ∀ i, 0 ≤ lo i)
    (hx : Best (fun i => up i + lo i) f 1 x)
    (law : gain f lo = d*g) (hg : 0 ≤ g) (hd : d ≤ E) :
    let P := 2 * gain f z
    let F := gain f x
    let H := g*(1-r)
    let C := P/2 + E*H
    (F ≤ C + r/2 ∧ C + r/2 ≤ P + E*H) ∧
    ∀ γ, γ ≤ 1/2 → ∀ y, Selection (fun i => up i + lo i) γ y →
      gain f y ≤ F ∧ gain f y ≤ C ∧ gain f y ≤ C + (1 - 2*γ)*(C-F) := by
  intro P F H C
  have h1 := h.price_bound hf hl hx.toSelection law hg hd
  have ha : F ≤ C + r/2 := by unfold F C P H; linarith only [h1]
  refine ⟨⟨ha,?_⟩,fun γ hm y hy => ⟨?_,?_,?_⟩⟩
  · unfold C P
    linarith only [h.threshold]
  · exact hx.dominate (fun i => (hf i).1) hy (by linarith)
  · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) h.range_r.1
    unfold C P H
    linarith only [hn,h.price_bound hf hl hy law hg hd]
  · have hn := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1 - 2*γ)
    unfold C P H
    unfold F C P H at hn
    linarith only [hn,h.price_bound hf hl hy law hg hd]

/-- The extra mean row in Appendix D follows by filling the upper half
and the entire lower side to one unit. -/
theorem mean_row (h : Half up f z r) (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ lo i)
    (hx : Best (fun i => up i + lo i) f 1 x)
    (hm : ∑ i, lo i ≤ 1/2) (law : gain f lo = d*g) (hg : 0 ≤ g) (hd : 27/100 ≤ d) :
    (2 * gain f z)/2 + 27/100*g ≤ gain f x := by
  let y (i : ι) := z i + lo i
  have hs : Selection (fun i => up i + lo i) (1/2 + ∑ i, lo i) y := by
    refine ⟨fun i => ⟨add_nonneg (h.range i).1 (hl i),
      add_le_add_left (h.range i).2 _⟩,?_⟩
    rw [show (∑ i, y i) = (∑ i, z i) + ∑ i, lo i from sum_add_distrib,h.mass]
  have hb := hx.dominate hf hs (by linarith)
  have eq : gain f y = gain f z + gain f lo := by simp only [gain,y,mul_add,sum_add_distrib]
  rw [eq,law] at hb
  linarith only [hb,mul_le_mul_of_nonneg_right hd hg]

/-- All four threshold inequalities of Appendix D.1. The last two use
the same threshold. -/
theorem band_rows (h : Half up f z r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hl : ∀ i, 0 ≤ lo i)
    (hx : Best (fun i => up i + lo i) f 1 x)
    (law : gain f lo = d*g) (hg : 0 ≤ g) (hg' : g ≤ 1) (hd : d ≤ E) (he : E ≤ 1/2)
    {l u : K} (hr : l ≤ r) (hr' : r ≤ u) :
    let P := 2 * gain f z
    let F := gain f x
    let H := g*(1-r)
    l ≤ P ∧ H ≤ (1-l)*g ∧ F ≤ P/2 + u/2 + E*(1-u)*g ∧
      2*F + (1-2*E)*H ≤ P + u + (1-u)*g := by
  intro P F H
  have cmp := (h.lemma_seven hf hl hx law hg hd).1.1
  have upper : E*g ≤ 1/2 := by
    exact (mul_le_mul_of_nonneg_right he hg).trans (mul_le_of_le_one_right (by norm_num) hg')
  have mul := mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr upper)
  have link := mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr hg')
  refine ⟨hr.trans h.threshold,?_,?_,?_⟩
  · unfold H
    linarith only [mul_le_mul_of_nonneg_right hr hg]
  · unfold F P
    linarith only [cmp,mul]
  · unfold F P H
    linarith only [cmp,link]

theorem single_rows (h : Half up f z r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hl : ∀ i, 0 ≤ lo i)
    (hx : Best (fun i => up i + lo i) f 1 x)
    (hm : ∑ i, lo i ≤ 1/2) (law : gain f lo = d*g) (hg : 0 ≤ g) (hd : 27/100 ≤ d)
    (he : d ≤ E) :
    let P := 2 * gain f z
    let F := gain f x
    let H := g*(1-r)
    (∀ y, Selection up (1/2) y → 2 * gain f y ≤ P) ∧ H ≤ g ∧
      F ≤ P + E*H ∧ P/2 + 27/100*g ≤ F := by
  have h7 := (h.lemma_seven hf hl hx law hg he).1
  exact ⟨fun y hy => mul_le_mul_of_nonneg_left (h.optimal y hy) (by norm_num),
    mul_le_of_le_one_right hg (sub_le_self _ h.range_r.1), h7.1.trans h7.2,
    h.mean_row (fun i => (hf i).1) hl hx hm law hg hd⟩

end Half
end ATSP.Scale.Ports
