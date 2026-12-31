/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Averaging the first potentially low gate

This part of Lemma 4 starts with the pointwise charge comparisons from
Steps 2 and 3. It proves Step 6 for any fixed choice of the code, retaining
the sharper error of half a trimming tolerance. The large-load test also
forces the lower input and output masses used in Appendix D.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scale

open ATSP.Certificate.Tour.Scales

variable {T : Finset ℝ} {ws : List Row} {w : Row} {d e : ℝ}

/-- The extra charge above the walk and both arms in the qualifying
orientation. The high deduction is H. On low scales the deduction from the
compulsory arms has the form Y + θ A₁ + (1 − θ) A₂. -/
def excess (d e H X Y A₂ s : ℝ) : ℝ :=
  if s * e < 1 then s*d*(2-X) - Y - (1-s*d)*A₂ else -H

theorem excess_low {s H Y A₁ A₂ O R : ℝ} (h : s*e < 1) :
    excess d e H (O+R+A₁) Y A₂ s =
      s*d*(2-O-R) - (Y+s*d*A₁+(1-s*d)*A₂) := by
  rw [excess,ite_eq_left h]
  ring

/-- Table 2 score for the fixed code. -/
def saving (w : Row) (p X Y A₂ : ℝ) : ℝ :=
  p*X + fraction w.a*Y + (fraction w.a - fraction w.l)*A₂

/-- Equation (10), prior to maximizing over the two half selections. -/
def reduction (w : Row) (p a b R H X Y A₂ : ℝ) : ℝ :=
  a + b + (R + (1 - fraction w.b)*H + saving w p X Y A₂)/2

namespace Distribution
variable (D : Distribution T ws)

theorem load_le_mean (hd : 0 ≤ d) (e : ℝ) :
    lowLoad D.law d e ≤ d * first D.law := by
  unfold lowLoad first
  rw [← avg_mul]
  apply D.inside.avg_mono
  intro s hs _
  simp only [id_eq]
  split
  · exact (mul_comm s d).le
  · exact mul_nonneg hd (by linarith)

theorem lower_mass (hd : 0 ≤ d) (hde : d ≤ e) (h : eta < lowLoad D.law d e) :
    27/100 < d ∧ 27/100 < e := by
  have cmp := (D.load_le_mean hd e).trans (mul_le_mul_of_nonneg_left D.mean_bound hd)
  have he : 27/100 < d := by
    unfold eta allowance at h
    linarith only [h,cmp]
  exact ⟨he, he.trans_le hde⟩

theorem average_excess (d e H X Y A₂ : ℝ) :
    avg D.law (excess d e H X Y A₂) =
      lowLoad D.law d e*(2-X) - lowProb D.law e*Y -
        (lowProb D.law e - lowLoad D.law d e)*A₂ - (1 - lowProb D.law e)*H := by
  let L : ℝ → ℝ := fun s => if s*e < 1 then s*d else 0
  let I : ℝ → ℝ := fun s => if s*e < 1 then 1 else 0
  have h : avg D.law (excess d e H X Y A₂) =
      avg D.law (fun s => (2-X)*L s - Y*I s - A₂*(I s - L s) - H*(1 - I s)) := by
    apply avg_congr
    intro p _
    unfold excess L I
    split <;> ring
  rw [h,avg_sub,avg_sub,avg_sub,avg_mul,avg_mul,avg_mul,avg_mul,avg_sub,avg_sub,D.normalized]
  change (2-X)*lowLoad D.law d e - Y*lowProb D.law e -
    A₂*(lowProb D.law e - lowLoad D.law d e) - H*(1 - lowProb D.law e) = _
  ring

theorem excess_bound (hd : 0 ≤ d) (hde : d ≤ e) (he : 0 < e) (hhalf : e < 1/2)
    (ht : 1/e ∈ T) (hr : Selected (1/e) 2 ws w)
    {H X Y A₂ : ℝ} (hh : 0 ≤ H) (hx : X ≤ 3) (hy : 0 ≤ Y) (ha : 0 ≤ A₂) :
    avg D.law (excess d e H X Y A₂) ≤ 2 * reference ws w d e -
      saving w (reference ws w d e) X Y A₂ + eps - (1 - fraction w.b)*H := by
  obtain ⟨u,hs,_,hα,hβ,_,_,hl,hu,hL⟩ := D.threshold hd hde he hhalf ht
  obtain rfl := hr.unique hs
  have hgap := sub_nonneg.mpr hu
  have hgain := mul_le_mul_of_nonneg_left hx hgap
  have ha₂ := mul_le_mul_of_nonneg_right (sub_le_sub hα (hu.trans hL)) ha
  have hsav := mul_le_mul_of_nonneg_right hα hy
  have hhi := mul_le_mul_of_nonneg_right hβ hh
  rw [D.average_excess,saving]
  linarith only [hgain,ha₂,hsav,hhi,hl]

private theorem pair_compare (f : Charge) {C : ℝ} (g : ℝ → ℝ)
    (h : ∀ s, 2 ≤ s → s < 3 → f s false + f s true ≤ C + g s) :
    2 * expectation D.law f ≤ C + avg D.law g := by
  unfold expectation
  rw [← avg_mul,← D.normalized C,← avg_add]
  apply D.inside.avg_mono
  exact fun s hs ht => by linarith only [h s hs ht]

/-- Lemma 4, Step 6. The estimate can be used after choosing the code with
the largest saving. The line at equality uses the high case. -/
theorem first_gate (hd : 0 ≤ d) (hde : d ≤ e) (he : 0 < e) (hhalf : e < 1/2)
    (ht : 1/e ∈ T) (hr : Selected (1/e) 2 ws w)
    {W a b R H X Y A₂ : ℝ} (hh : 0 ≤ H) (hx : X ≤ 3) (hy : 0 ≤ Y) (ha : 0 ≤ A₂)
    (f : Charge) (cost : ∀ s, 2 ≤ s → s < 3 →
      f s false + f s true ≤ 2*(W + (2-a-b)) - R + excess d e H X Y A₂ s) :
    expectation D.law f ≤ W + 2 + reference ws w d e + eps/2 -
      reduction w (reference ws w d e) a b R H X Y A₂ := by
  have hv := D.pair_compare f _ cost
  have hu := D.excess_bound hd hde he hhalf ht hr hh hx hy ha
  unfold reduction
  linarith only [hv,hu]

/-- The first node can use the ordinary choice when the reference load
is small. This also covers zero lower input with positive exit amount. -/
theorem ordinary_first (hd : 0 ≤ d) (hde : d ≤ e) (he : 0 < e) (hhalf : e < 1/2)
    (ht : 1/e ∈ T) (hr : Selected (1/e) 2 ws w) (hs : reference ws w d e ≤ eta + eps)
    {A : ℝ} (ha : 1 ≤ A) (f : Charge)
    (cost : ∀ s, 2 ≤ s → s < 3 →
      f s false + f s true ≤ 6*A + (if s*e < 1 then 2*(s*d) else 0)) :
    expectation D.law f ≤ (allowance + eps) * A := by
  obtain ⟨u,hrow,_,_,_,_,_,_,hu,_⟩ := D.threshold hd hde he hhalf ht
  obtain rfl := hr.unique hrow
  have h := D.pair_compare f (fun s => if s*e < 1 then 2*(s*d) else 0) cost
  have eq : avg D.law (fun s => if s*e < 1 then 2*(s*d) else 0) =
      2 * lowLoad D.law d e := by
    unfold lowLoad
    rw [← avg_mul]
    exact avg_congr fun _ _ => by simp only [mul_ite,mul_zero]
  rw [eq] at h
  linarith only [h,D.small_load hu hs ha]

end Distribution
end ATSP.Scale
