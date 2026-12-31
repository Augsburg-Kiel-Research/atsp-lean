/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Heights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-! # The height argument of Lemma 8

At a height covered by two or more images the non-discounted halves pay
a full unit. With a single covering image we use (19), paying the remaining
fraction from the selected top portion of the prefix deficiencies.
-/

@[expose] public section
namespace ATSP.Local
open Finset Scale.Ports
variable {I J : Type*} [Fintype I] [Fintype J]

def phi (c u : ℚ) : ℚ := min (1/2) (c*u)

theorem phi_le (c u : ℚ) : phi c u ≤ 1/2 := min_le_left _ _

theorem phi_mono {c u v : ℚ} (hc : 0 ≤ c) (hu : u ≤ v) : phi c u ≤ phi c v :=
  min_le_min_left _ (mul_le_mul_of_nonneg_left hu hc)

theorem selected_tail {p z : I → ℚ} {q : ℚ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (P D : I → ℚ) (hn : ∀ i, 0 ≤ P i) (hpair : (∑ i, p i * P i) + q ≤ 1)
    {G r k c : ℚ} (hk : 0 < k) (hc : 0 < c)
    (hi : ∀ i, r ≤ G - k*D i → P i = 1)
    (hz : ∀ t, min (1/(2*c)) (∑ i, if t < D i then p i else 0) ≤
      ∑ i, if t < D i then z i else 0) :
    phi c q ≤ ∑ i, if G - k*D i < r then c*z i else 0 := by
  let t := (G-r)/k
  have iff (i : I) : t < D i ↔ G - k*D i < r := by
    unfold t
    rw [div_lt_iff₀ hk]
    constructor <;> intro h <;> linarith
  have sub : q ≤ ∑ i, if t < D i then p i else 0 := by
    have le : (∑ i, p i) ≤ (∑ i, p i * P i) + ∑ i, if t < D i then p i else 0 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases h : t < D i
      · rw [ite_eq_left h]
        exact le_add_of_nonneg_left (mul_nonneg (hp i) (hn i))
      · rw [ite_eq_right h,hi i (le_of_not_gt (mt (iff i).mpr h)),mul_one,add_zero]
    rw [hs] at le
    linarith only [hpair,le]
  have first : c*(1/(2*c)) = 1/2 := by
    rw [← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have eq : phi c q = c*min (1/(2*c)) q := by
    rw [mul_min_of_nonneg _ _ hc.le,first]
    rfl
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_left ((min_le_min_left _ sub).trans (hz t)) hc.le)
  simp only [mul_sum,iff,mul_ite,mul_zero,le_refl]

private theorem at_height {p z D : I → ℚ} {q b W : J → ℚ}
    {P : I → J → ℚ} {G k c r : ℚ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hn : ∀ i j, 0 ≤ P i j)
    (hpair : ∀ j, (∑ i, p i * P i j) + q j ≤ 1)
    (hk : 0 < k) (hc : 0 < c) (hz0 : ∀ i, 0 ≤ z i)
    (hz : ∀ t, min (1/(2*c)) (∑ i, if t < D i then p i else 0) ≤
      ∑ i, if t < D i then z i else 0)
    (hr : r ≤ G) (far : ∃ j, active (b-W) b r j)
    (paths : ∀ i, r ≤ G - k*D i → ∃ j, active (b-W) b r j ∧ P i j = 1) :
    1 ≤ (∑ j, if active (b-W) b r j then 1 - phi c (q j) else 0) +
      ∑ i, if active (fun i => G - k*D i) (fun _ => G) r i then c*z i else 0 := by
  classical
  obtain ⟨j,hj⟩ := far
  let u := fun j => if active (b-W) b r j then 1 - phi c (q j) else 0
  have un (a : J) : 0 ≤ u a := by
    unfold u
    split
    · linarith only [phi_le c (q a)]
    · exact le_rfl
  have uj : u j = 1 - phi c (q j) := ite_eq_left hj
  by_cases other : ∃ a, active (b-W) b r a ∧ a ≠ j
  · obtain ⟨a,ha,ne⟩ := other
    apply le_add_of_le_of_nonneg
    · have h := sum_le_sum_of_subset_of_nonneg (f := u) (subset_univ ({a,j} : Finset J))
        (fun i _ _ => un i)
      rw [sum_pair ne,uj,show u a = 1 - phi c (q a) from ite_eq_left ha] at h
      exact le_trans (by linarith only [phi_le c (q a),phi_le c (q j)]) h
    · exact sum_nonneg fun i _ => by split; exact mul_nonneg hc.le (hz0 i); exact le_rfl
  · have sole (i) (hi : r ≤ G - k*D i) : P i j = 1 := by
      obtain ⟨a,ha,eq⟩ := paths i hi
      have e : a = j := by_contra fun neq => other ⟨a,ha,neq⟩
      exact e ▸ eq
    have h := selected_tail hp hs (fun i => P i j) D (fun i => hn i j) (hpair j)
      hk hc sole hz
    have first := single_le_sum (f := u) (fun i _ => un i) (mem_univ j)
    rw [uj] at first
    apply le_trans (b := (1-phi c (q j)) + phi c (q j)) (by linarith)
    refine add_le_add first (h.trans_eq (sum_congr rfl fun i _ => ?_))
    simp [active,hr]

/-- Summation of (19) over all heights. No approximation of endpoints
or of the selected mass is needed. -/
theorem interval_bound {p D : I → ℚ} {q b W : J → ℚ}
    {P : I → J → ℚ} {G k c : ℚ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hn : ∀ i j, 0 ≤ P i j)
    (hpair : ∀ j, (∑ i, p i * P i j) + q j ≤ 1)
    (hk : 0 < k) (hc : 1 ≤ c) (hd : ∀ i, 0 ≤ D i) (hw : ∀ j, 0 ≤ W j)
    (far : ∀ r, 0 < r → r ≤ G → ∃ j, active (b-W) b r j)
    (paths : ∀ i r, 0 < r → r ≤ G - k*D i → ∃ j, active (b-W) b r j ∧ P i j = 1) :
    ∃ z, Selection p (1/(2*c)) z ∧
      (∑ j, W j * phi c (q j)) ≤ (∑ j, W j) - G + k*c*gain D z := by
  have cp : 0 < c := by linarith
  obtain ⟨z,hz,hz'⟩ := top_portion hp hs D (by positivity : 0 < 1/(2*c))
    ((div_le_one (by positivity : 0 < 2*c)).mpr (by linarith))
  let lo : J ⊕ I → ℚ := Sum.elim (b-W) (fun i => G - k*D i)
  let hi : J ⊕ I → ℚ := Sum.elim b (fun _ => G)
  let w : J ⊕ I → ℚ := Sum.elim (fun j => 1-phi c (q j)) (fun i => c*z i)
  have nn (a) : 0 ≤ w a := by
    cases a with
    | inl j => exact sub_nonneg.mpr ((phi_le c (q j)).trans (by norm_num))
    | inr i => exact mul_nonneg cp.le (hz.range i).1
  have ends (a) : lo a ≤ hi a := by
    cases a with
    | inl j => exact sub_le_self _ (hw j)
    | inr i => exact sub_le_self _ (mul_nonneg hk.le (hd i))
  have cov (r) (pr : 0 < r) (rg : r ≤ G) :
      1 ≤ ∑ a, if active lo hi r a then w a else 0 := by
    rw [Fintype.sum_sum_type]
    exact at_height hp hs hn hpair hk cp (fun i => (hz.range i).1) hz' rg (far r pr rg)
      (fun i => paths i r pr)
  have bound := height_sum lo hi w G nn ends cov
  rw [Fintype.sum_sum_type] at bound
  have left : (∑ j, w (.inl j) * (hi (.inl j) - lo (.inl j))) =
      (∑ j, W j) - ∑ j, W j * phi c (q j) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [w,hi,lo,Sum.elim_inl,Pi.sub_apply]
    ring
  have right : (∑ i, w (.inr i) * (hi (.inr i) - lo (.inr i))) = k*c*gain D z := by
    rw [gain,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w,hi,lo,Sum.elim_inr]
    ring
  rw [left,right] at bound
  exact ⟨z,hz,by linarith only [bound]⟩

end ATSP.Local
