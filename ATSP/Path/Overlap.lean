/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Shift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Prices of concatenated candidates in the path problem -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

variable {V : Type*} [DecidableEq V] {T : Finset V} {v i s t : V} {l m : List V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {H L : View V}
    {a b ξ u w F J : ℚ} {P Q : Bundle V}

def joined (Y : A → ℚ) (L H : View V) (u w : ℚ) :=
  B*weighted Y (united L H) - (u+w)

/-- Bracketed term in (15). -/
def paired (Y : A → ℚ) (L H : View V) := weighted Y (fun R => cross (L R) (H R))

omit [DecidableEq V] in
theorem paired_swap (Y : A → ℚ) (L H : View V) : paired Y L H = paired Y H L := by
  refine sum_congr rfl fun R _ => ?_
  unfold cross
  ring

theorem paired_le (hy : ∀ R, 0 ≤ Y R) (hl : Covers v A L) (hh : Covers v A H)
    (hu : u ≤ weighted Y L - weighted Y (central v)/2)
    (hw : w ≤ weighted Y H - weighted Y (central v)/2)
    {r t : View V} (hr : r = L ∨ r = virtual v L) (ht : t = H ∨ t = virtual v H) :
    paired Y r t ≤ joined Y L H u w := by
  have cmp : paired Y r t ≤ B*weighted Y (united L H) -
      (weighted Y L + weighted Y H - weighted Y (central v)) := by
    unfold paired weighted
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun R _ => ?_
    by_cases hv : v ∈ R.val
    · have h₁ := hl R.val R.property hv
      have h₂ := hh R.val R.property hv
      rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;>
        simp only [united,cross,virtual,central,hv,ite_true,h₁,h₂,B,K] <;> linarith only [hy R]
    · rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;>
        simp only [united,cross,virtual,central,hv,ite_false,B,K] <;> exact le_of_eq (by ring)
  unfold joined
  linarith only [cmp,hu,hw]

variable [Fintype V]

section
variable (h : Valid x T v A P)
include h

theorem paired_mean (Y : A → ℚ) (H : View V) :
    paired Y (virtual v P.visit) H =
      ∑ i, P.weight i * paired Y (virtual v (P.row i).indicator) H := by
  unfold paired weighted
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin P.n)))]
  refine sum_congr rfl fun R _ => ?_
  let y := Y R
  let t := H R.val
  let z := fun i => virtual v (P.row i).indicator R.val
  have eq (i) : P.weight i * (y * cross (z i) t) =
      (y*(K-B*t)) * (P.weight i*z i) + (y*K*t)*P.weight i := by
    unfold cross
    ring
  change y * cross (virtual v P.visit R.val) t = ∑ i, P.weight i * (y * cross (z i) t)
  rw [h.view_mean]
  simp only [eq,sum_add_distrib,← mul_sum,h.unit]
  unfold z cross
  ring

theorem paired_bound (Y : A → ℚ) (H : View V) (S : ℚ)
    (he : ∀ i, paired Y (virtual v (P.row i).indicator) H ≤ S) :
    paired Y (virtual v P.visit) H ≤ S := by
  rw [paired_mean h]
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (h.positive i).le) ?_
  rw [← sum_mul,h.unit,one_mul]

end

variable (p : Side x T v Y P a F) (q : Side (rev x) T v Y Q b J)

def Failures (p : Side x T v Y P a F) (q : Side (rev x) T v Y Q b J) (ξ : ℚ) :=
  ∀ s l, p.named s l → ∀ t m, q.named t m →
    joined Y (see s l) (see t m) (fare Y s l) (fare Y t m) ≤ K + ξ

theorem pair_bounds (hy : ∀ R, 0 ≤ Y R) (bad : Failures p q ξ) :
    paired Y (virtual v P.visit) (virtual v Q.visit) ≤ K+ξ ∧
    paired Y (virtual v P.visit) (see q.far q.trail) ≤ K+ξ ∧
    paired Y (see p.far p.trail) (virtual v Q.visit) ≤ K+ξ ∧
    paired Y (see p.far p.trail) (see q.far q.trail) ≤ K+ξ := by
  have test {s l t m} (hs : p.named s l) (ht : q.named t m)
      (hl : Legal x T v A s l) (hm : Legal (rev x) T v A t m)
      {r u : View V} (hr : r = see s l ∨ r = virtual v (see s l))
      (hu : u = see t m ∨ u = virtual v (see t m)) : paired Y r u ≤ K+ξ :=
    (paired_le hy (see_covers hl.route A) (see_covers hm.route A)
      (hl.price hy) (hm.price hy) hr hu).trans (bad s l hs t m ht)
  have pe : p.named p.far p.trail := .inl ⟨rfl,rfl⟩
  have qe : q.named q.far q.trail := .inl ⟨rfl,rfl⟩
  have pm (i) : p.named (P.row i).start (P.row i).tail := .inr ⟨i,rfl,rfl⟩
  have qm (i) : q.named (Q.row i).start (Q.row i).tail := .inr ⟨i,rfl,rfl⟩
  refine ⟨paired_bound p.valid _ _ _ (fun i => ?_),
    paired_bound p.valid _ _ _ (fun i => ?_),?_,test pe qe p.path q.path (.inl rfl) (.inl rfl)⟩
  · rw [paired_swap]
    refine paired_bound q.valid _ _ _ (fun j => ?_)
    rw [paired_swap]
    exact test (pm i) (qm j) (p.valid.legal i) (q.valid.legal j) (.inr rfl) (.inr rfl)
  · exact test (pm i) qe (p.valid.legal i) q.path (.inr rfl) (.inl rfl)
  · rw [paired_swap]
    refine paired_bound q.valid _ _ _ (fun j => ?_)
    rw [paired_swap]
    exact test pe (qm j) p.path (q.valid.legal j) (.inl rfl) (.inr rfl)

theorem tests (hy : ∀ R, 0 ≤ Y R)
    (pair : ∀ R ∈ A, v ∉ R → P.visit R + Q.visit R ≤ 1) (bad : Failures p q ξ) :
    Point.Tests ⟨a,b,F,J⟩ ξ := by
  intro z g hg hz
  obtain ⟨hn,hf,hj,hg⟩ := hg
  let L := virtual v P.visit
  let H := virtual v Q.visit
  let I := see q.far q.trail
  have cmp (R : A) :
      (coef z + g*K)*L R + coef (-z)*H R + g*inc z g*I R ≤
        cross (L R) (H R) + g*cross (L R) (I R) := by
    refine shift ?_ ?_ ?_ ?_ hn hz
    · unfold L virtual
      split
      · norm_num
      · exact p.valid.visit_nn _
    · unfold H virtual
      split
      · norm_num
      · exact q.valid.visit_nn _
    · unfold L H virtual
      split
      · norm_num
      · exact pair _ R.property ‹_›
    · unfold I see hit
      split <;> simp
  have avg :
      (coef z + g*K)*weighted Y L + coef (-z)*weighted Y H + g*inc z g*weighted Y I ≤
        paired Y L H + g*paired Y L I := by
    unfold paired weighted
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    have hh := mul_le_mul_of_nonneg_left (cmp R) (hy R)
    simp only [mul_add,mul_left_comm (Y R)] at hh
    exact hh
  have le : 0 ≤ coef z + g*K := add_nonneg hf (mul_nonneg hn (by unfold K; norm_num))
  have lhs := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (p.valid.weighted_bound hy p.low p.mean) le)
    (mul_le_mul_of_nonneg_left (q.valid.weighted_bound hy q.low q.mean) hj))
    (mul_le_mul_of_nonneg_left (q.extreme_bound hy) (mul_nonneg hn hg))
  obtain ⟨h₁,h₂,_⟩ := pair_bounds p q hy bad
  exact (lhs.trans avg).trans ((add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hn)).trans_eq
    (by ring))

theorem rows (hy : ∀ R, 0 ≤ Y R)
    (pair : ∀ R ∈ A, v ∉ R → P.visit R + Q.visit R ≤ 1) (bad : Failures p q ξ) :
    Point.Rows ⟨a,b,F,J⟩ ξ := by
  refine ⟨tests p q hy pair bad,tests q p hy
    (fun R h hv => (add_comm _ _).le.trans (pair R h hv)) ?_⟩
  intro s l hs t m ht
  have h := bad _ _ ht _ _ hs
  have eq : united (see s l) (see t m) = united (see t m) (see s l) := by
    funext R
    unfold united
    ring
  rw [joined,eq,add_comm]
  exact h

end ATSP.Path.Short
