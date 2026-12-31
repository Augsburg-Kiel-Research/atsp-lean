/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Fare
public import ATSP.Local.Portion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Lemma 8 with the three bounds and the two partners from (16)

For each partner and each true starting point, the hypothesis uses just
one shortest image path. It is independent of the parameter c. Both
directions of the graph use the same theorem.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank

variable {V : Type*} [DecidableEq V] {T : Finset V} {v i s : V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {H L : View V}
    {a ξ w c F C : ℚ} {D : V → ℚ} {P Q : Bundle V}

/-- One failed additional candidate for each starting vertex. -/
def Tested (x : Amount V) (T : Finset V) (v : V) (Y : A → ℚ)
    (H : View V) (w ξ : ℚ) : Prop :=
  ∃ d : Dist x T v A (imageWeight Y H), ∀ s ∈ T, ∃ l,
    Legal x T v A s l ∧ cost (v := v) (imageWeight Y H) s l = d.d s ∧
    joined Y (see s l) H (fare Y s l) w ≤ K + ξ

theorem tested_or_good (h : Shores x T A) (strong : Prices.Strong x T) (hv : v ∈ T)
    (hy : ∀ R, 0 ≤ Y R) (hn : ∀ R, 0 ≤ H R) (w ξ : ℚ) :
    Tested x T v Y H w ξ ∨ ∃ s ∈ T, ∃ l, Legal x T v A s l ∧
      K + ξ < joined Y (see s l) H (fare Y s l) w := by
  obtain ⟨d⟩ := distances h strong hv (imageWeight_nn hy hn)
  by_cases good : ∃ s ∈ T, ∃ l, Legal x T v A s l ∧
      K + ξ < joined Y (see s l) H (fare Y s l) w
  · exact .inr good
  refine .inl ⟨d,fun s hs => ?_⟩
  obtain ⟨l,hl,eq⟩ := d.witness _ hs
  exact ⟨l,hl,eq,le_of_not_gt fun gt => good ⟨_,hs,_,hl,gt⟩⟩

def col (c : ℚ) (q σ : View V) : View V :=
  fun R => σ R * (B * phi c (q R) - 1)

/-- The virtual coefficient of a central set is at most K/2. -/
theorem central_bound (hy : ∀ R, 0 ≤ Y R) (hh : Covers v A H)
    (Q : Bundle V) (c : ℚ) (hL : L = H ∨ L = virtual v H) :
    weighted Y (col c (virtual v Q.visit) L) ≤
      B*common Y v H (fun R => phi c (Q.visit R)) - weighted Y H +
        (1 + K/2)*weighted Y (central v) := by
  unfold common weighted
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  by_cases hr : v ∈ R.val
  · have hh' := hh R.val R.property hr
    have le := mul_le_mul_of_nonneg_left (phi_le c (1/2)) (hy R)
    rcases hL with rfl|rfl <;>
      simp only [col,central,virtual,hr,ite_true,hh',B,K] <;> linarith only [le,hy R]
  · rcases hL with rfl|rfl <;> simp only [col,central,virtual,hr,ite_false] <;>
      exact le_of_eq (by ring)

variable [Fintype V]

/-- Fixed-partner version, valid for either half-price convention on
central sets. -/
theorem fixed_partner
    (hs : Shores x T A) (he : ∀ R ∈ A, R.Nonempty) (hy : ∀ R, 0 ≤ Y R)
    (hp : Valid x T v A P) (hq : Valid (rev x) T v A Q)
    (pair : ∀ R ∈ A, v ∉ R → P.visit R + Q.visit R ≤ 1)
    (hd : ∀ i ∈ T, 0 ≤ D i) (far : ∃ i ∈ T, D i = 0)
    (low : ∀ s l, Legal x T v A s l → 1 - a - D s ≤ fare Y s l)
    (portion : Portions P D F C)
    (hh : Covers v A H) (hn : ∀ R, 0 ≤ H R)
    (hw : w ≤ weighted Y H - weighted Y (central v)/2)
    (test : Tested x T v Y H w ξ) (hL : L = H ∨ L = virtual v H)
    (hc : 1 ≤ c) {D₀ : ℚ} (hD : D₀ = F ∨ D₀ = C ∨ D₀ = C + (1-1/c)*(C-F)) :
    weighted Y (col c (virtual v Q.visit) L) ≤ K*a + ξ + K*c*D₀ := by
  obtain ⟨d,fail⟩ := test
  have le := hp.image_bound hs (imageWeight_nn hy hn) pair d hd (by norm_num [K,B] : 0 < K/B) hc
    (common_lower hh hy hn hs he d hw low fail) far portion D₀ hD
  rw [sum_imageWeight hs he hh] at le
  have h := (discount_le hs he hy hn (fun _ _ => hq.mono)
    (zero_le_one.trans hc) v).trans le
  apply (central_bound hy hh Q c hL).trans
  unfold goalPrice B K at h
  unfold B K
  linarith only [h]

theorem Valid.averaged (hq : Valid x T v A Q) (q : View V) (c : ℚ) (Y : A → ℚ) :
    weighted Y (col c q (virtual v Q.visit)) =
      ∑ i, Q.weight i * weighted Y (col c q (virtual v (Q.row i).indicator)) := by
  simp only [weighted,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin Q.n)))]
  refine sum_congr rfl fun R _ => ?_
  by_cases hv : v ∈ R.val
  · simp only [col,virtual,hv,ite_true,← sum_mul,hq.unit,one_mul]
  · simp only [col,virtual,hv,ite_false,Bundle.visit,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- Use any of the three bounds and average with the given weights on
the suffix list. The conclusion is the interval field of the pivot
hypotheses for a forward or a reversed pivot. -/
theorem lemma_eight
    (hs : Shores x T A) (he : ∀ R ∈ A, R.Nonempty) (hy : ∀ R, 0 ≤ Y R)
    (hp : Valid x T v A P) (hq : Valid (rev x) T v A Q)
    (pair : ∀ R ∈ A, v ∉ R → P.visit R + Q.visit R ≤ 1)
    (hd : ∀ i ∈ T, 0 ≤ D i) (far : ∃ i ∈ T, D i = 0)
    (low : ∀ s l, Legal x T v A s l → 1 - a - D s ≤ fare Y s l)
    (portion : Portions P D F C)
    {t : V} {u : List V} (hi : Legal (rev x) T v A t u)
    (testI : Tested x T v Y (see t u) (fare Y t u) ξ)
    (testQ : ∀ i, Tested x T v Y (Q.row i).indicator
      (fare Y (Q.row i).start (Q.row i).tail) ξ)
    (hc : 1 ≤ c) {D₀ : ℚ} (hD : D₀ = F ∨ D₀ = C ∨ D₀ = C + (1-1/c)*(C-F))
    {σ : View V} (hσ : σ = see t u ∨ σ = virtual v Q.visit) :
    weighted Y (col c (virtual v Q.visit) σ) ≤ K*a + ξ + K*c*D₀ := by
  rcases hσ with rfl|rfl
  · exact fixed_partner hs he hy hp hq pair hd far low portion (see_covers hi.route A)
      (fun _ => hit_nonneg _ _ _) (hi.price hy) testI (.inl rfl) hc hD
  · rw [hq.averaged]
    refine le_trans (b := ∑ i, Q.weight i * (K*a + ξ + K*c*D₀)) ?_
      (by rw [← sum_mul,hq.unit,one_mul])
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq.positive i).le
    have hl : Legal (rev x) T v A (Q.row i).start (Q.row i).tail :=
      ⟨(hq.inward i).inside,hq.simple i,hq.once i⟩
    exact fixed_partner hs he hy hp hq pair hd far low portion (see_covers hl.route A)
      (fun _ => hit_nonneg _ _ _) (hl.price hy) (testQ i) (.inr rfl) hc hD

end ATSP.Local
