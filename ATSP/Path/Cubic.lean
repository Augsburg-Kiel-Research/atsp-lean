/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Samples
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The loss from an adaptive choice among three samples (Lemma 19)

A finite layer argument avoids integration. Subtract the smallest strictly
positive value simultaneously at every positive atom. The minimum over
three samples loses that value precisely when all three atoms were positive.
The cubic estimates use rational supporting tangents.
-/

@[expose] public section
namespace ATSP.Path
open Finset

def Cubic (η γ : ℚ) : Prop := ∀ s : ℚ, 0 ≤ s → s - s ^ 3 ≤ η * s + γ

theorem cubic_tangent {η γ : ℚ} (t : ℚ) (ht : 0 ≤ t)
    (h₁ : 1 - η ≤ 3 * t ^ 2) (h₂ : 2 * t ^ 3 ≤ γ) : Cubic η γ := by
  intro s hs
  have he := mul_nonneg (sq_nonneg (s - t)) (show 0 ≤ s + 2 * t by linarith)
  linarith [mul_le_mul_of_nonneg_right h₁ hs]

theorem cubic_range : Cubic 0 (77 / 200) :=
  cubic_tangent 0.57736 (by norm_num) (by norm_num) (by norm_num)

theorem cubic_median : Cubic (24 / 125) (7 / 25) :=
  cubic_tangent 0.519 (by norm_num) (by norm_num) (by norm_num)

variable {V F : Type*} [Fintype F] (Q : Ports V F)

def leastOfThree (f : V → ℚ) (i j k : V) := min (f i) (min (f j) (f k))

private theorem remove_layer (f : V → ℚ) (δ : ℚ) (h : ∀ i, 0 ≤ f i)
    (hp : ∀ i, 0 < f i → δ ≤ f i) :
    let I := fun i => if 0 < f i then (1 : ℚ) else 0
    let g := fun i => f i - δ * I i
    leastOfThree g = fun i j k => leastOfThree f i j k - δ * (I i * I j * I k) := by
  intro I g
  have ge (i : V) : 0 ≤ g i := by
    unfold g I
    split
    · next hi => rw [mul_one]; exact sub_nonneg.mpr (hp i hi)
    · rw [mul_zero,sub_zero]; exact h i
  have ze (i : V) (hi : f i = 0) : g i = 0 := by simp [g,I,hi]
  funext i j k
  unfold leastOfThree
  rcases (h i).eq_or_lt with hi|hi
  · rw [ze i hi.symm,min_eq_left (le_min (ge j) (ge k)),← hi,min_eq_left (le_min (h j) (h k))]
    simp [I,← hi]
  rcases (h j).eq_or_lt with hj|hj
  · rw [ze j hj.symm,min_eq_left (ge k),min_eq_right (ge i),← hj,min_eq_left (h k),
      min_eq_right (h i)]
    simp [I,← hj]
  rcases (h k).eq_or_lt with hk|hk
  · rw [ze k hk.symm,min_eq_right (ge j),min_eq_right (ge i),← hk,min_eq_right (h j),
      min_eq_right (h i)]
    simp [I,← hk]
  simp [g,I,hi,hj,hk,min_sub_sub_right]

variable [Fintype V] {η γ H L : ℚ}

theorem minimum_loss (hc : Cubic η γ) (hg : 0 ≤ γ) (f : V → ℚ)
    (hn : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ H) (hh : 0 ≤ H) :
    Q.mean f - Q.triple (leastOfThree f) ≤ η * Q.mean f + γ * H := by
  classical
  let R := univ.filter (fun i => 0 < f i)
  have he (i) : i ∈ R ↔ 0 < f i := by simp [R]
  clear_value R
  induction R using Finset.strongInductionOn generalizing f H with
  | _ R ih =>
    by_cases ne : R.Nonempty
    swap
    · have hz : f = fun _ => 0 := funext fun i =>
        le_antisymm (le_of_not_gt fun hi => ne ⟨i,(he i).mpr hi⟩) (hn i)
      rw [hz,Q.const,show leastOfThree (fun _ : V => 0) = fun _ _ _ => 0 by
        funext; simp [leastOfThree],Q.triple_const]
      simpa only [sub_zero,mul_zero,zero_add] using mul_nonneg hg hh
    obtain ⟨i,hi,hm⟩ := exists_min_image R f ne
    let δ := f i
    have hd : 0 < δ := (he i).mp hi
    have hp (j) (hj : 0 < f j) : δ ≤ f j := hm j ((he j).mpr hj)
    let I (j : V) : ℚ := if 0 < f j then 1 else 0
    let g (j : V) := f j - δ * I j
    have bounds (j) : 0 ≤ g j ∧ g j ≤ H - δ := by
      unfold g I
      split
      · next hj => rw [mul_one]; exact ⟨sub_nonneg.mpr (hp j hj),sub_le_sub (hu j) le_rfl⟩
      · next hj =>
        rw [mul_zero,sub_zero,le_antisymm (le_of_not_gt hj) (hn j)]
        exact ⟨le_rfl,sub_nonneg.mpr (hu i)⟩
    let S := univ.filter (fun j => 0 < g j)
    have mem (j) : j ∈ S ↔ 0 < g j := by simp [S]
    have lt : S ⊂ R := by
      constructor
      · intro j hj
        refine (he j).mpr ?_
        by_contra! h
        have h' := (mem j).mp hj
        simp [g,I,not_lt_of_ge h] at h'
      · intro sub
        have h' := (mem i).mp (sub hi)
        simp [g,I,show 0 < f i from hd,δ] at h'
    have hrec := ih S lt g (fun j => (bounds j).1) (fun j => (bounds j).2)
      (sub_nonneg.mpr (hu i)) mem
    have hi0 : 0 ≤ Q.mean I := Q.le_mean (fun j => by unfold I; split <;> simp)
    have hmin : leastOfThree g = fun a b c =>
        leastOfThree f a b c - δ * (I a * I b * I c) := remove_layer f δ hn hp
    have hmean : Q.mean g = Q.mean f - δ * Q.mean I := by unfold g; rw [Ports.sub,Ports.mul]
    rw [hmean,hmin,Ports.triple_sub,Ports.triple_mul,Ports.triple_product] at hrec
    linarith [mul_le_mul_of_nonneg_left (hc _ hi0) hd.le]

def highestOfThree (f : V → ℚ) (i j k : V) := max (f i) (max (f j) (f k))

def loss (Q : Ports V F) (f : V → ℚ) := Q.triple (highestOfThree f) - Q.mean f

theorem maximum_loss (hc : Cubic η γ) (hg : 0 ≤ γ) (f : V → ℚ)
    (hl : ∀ i, L ≤ f i) (hu : ∀ i, f i ≤ H) (hh : L ≤ H) :
    loss Q f ≤ η * (H - Q.mean f) + γ * (H - L) := by
  have he := minimum_loss Q hc hg (fun i => H - f i) (fun i => sub_nonneg.mpr (hu i))
    (fun i => sub_le_sub le_rfl (hl i)) (sub_nonneg.mpr hh)
  have hm : leastOfThree (fun i => H - f i) = fun i j k => H - highestOfThree f i j k := by
    funext i j k
    unfold leastOfThree highestOfThree
    rcases le_total (f j) (f k) with h|h
    · rw [max_eq_right h,min_eq_right (sub_le_sub le_rfl h)]
      rcases le_total (f i) (f k) with hi|hi
      · rw [max_eq_right hi,min_eq_right (sub_le_sub le_rfl hi)]
      · rw [max_eq_left hi,min_eq_left (sub_le_sub le_rfl hi)]
    · rw [max_eq_left h,min_eq_left (sub_le_sub le_rfl h)]
      rcases le_total (f i) (f j) with hi|hi
      · rw [max_eq_right hi,min_eq_right (sub_le_sub le_rfl hi)]
      · rw [max_eq_left hi,min_eq_left (sub_le_sub le_rfl hi)]
  rw [hm,Ports.sub,Ports.const,Ports.triple_sub,Ports.triple_const] at he
  unfold loss
  linarith

end ATSP.Path
