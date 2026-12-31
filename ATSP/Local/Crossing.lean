/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Images
public import ATSP.Local.IntervalBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Every path from above a height hits an image carrying that height -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Network Prices

variable {V : Type*} [DecidableEq V] {T R : Finset V} {v i j s : V}
    {x : Amount V} {A : Finset (Finset V)} {l : List V} {W : Image A v → ℚ}

theorem hit_cons_le (R : Finset V) (s i : V) (l : List V) :
    hit R i l ≤ hit R s (i :: l) := by
  by_cases hs : s ∈ R
  · rw [show hit R s (i :: l) = 1 by simp [hit,hs]]
    exact hit_le _ _ _
  · simp [hit,hs]

theorem hit_cons_eq (h : s ∈ R → i ∈ R) (l : List V) :
    hit R s (i :: l) = hit R i l := by
  by_cases hs : s ∈ R
  · simp [hit,h hs,hs]
  · simp [hit,hs]

theorem Admissible.tail (h : Admissible x T v A s (i :: l)) :
    Admissible x T v A i l := by
  refine ⟨h.route.tail,fun R hr hv => ?_⟩
  have hh := h.central R hr hv
  unfold Once at hh ⊢
  rw [entries_cons] at hh
  by_cases hs : s ∈ R <;> by_cases hi : i ∈ R <;>
    simp [enters,hs,hi] at hh ⊢ <;> linarith

def safe (A : Finset (Finset V)) (v s i : V) :=
  ∀ R ∈ A, v ∈ R → s ∈ R → i ∈ R

theorem Admissible.safe (h : Admissible x T v A s (i :: l)) : Local.safe A v s i := by
  intro R hr hv hs
  have g : hit R i l = 1 := ite_eq_right (not_disjoint_iff.mpr
    ⟨v,List.mem_toFinset.mpr (List.mem_of_getLast? h.route.tail.last),hv⟩)
  have he := h.central R hr hv
  rw [hit_eq (h.tail.central R hr hv)] at g
  by_contra hn
  simp [Once,entries_cons,enters,hs,hn] at he g
  linarith

theorem Admissible.cons (h : Admissible x T v A i l) (hs : s ∈ T)
    (he : 0 < x (s,i)) (ok : Local.safe A v s i) : Admissible x T v A s (i :: l) := by
  refine ⟨h.route.cons hs he,fun R hr hv => ?_⟩
  have hh := h.central R hr hv
  unfold Once at hh ⊢
  rw [entries_cons]
  by_cases hs' : s ∈ R
  · simp [enters,hs',ok R hr hv hs'] at hh ⊢
    exact hh
  · by_cases hi : i ∈ R <;> simp [enters,hs',hi] at hh ⊢ <;> linarith

namespace Dist
variable (D : Dist x T v A W)

theorem at_pivot (hv : v ∈ T) : D.d v ≤ 0 := by
  have ok : Admissible x T v A v [] := by
    refine ⟨⟨⟨List.isChain_singleton _,rfl⟩,by simp [hv]⟩,fun R _ hr => ?_⟩
    simp [Once,entries,Network.charge,hr]
  have low := D.lower _ _ ok
  have hh (M : Image A v) : hit M.val v [] = 0 := by simp [hit,M.misses]
  simpa only [cost,hh,mul_zero,sum_const_zero] using low

theorem step (hs : s ∈ T) (hi : i ∈ T) (he : 0 < x (s,i)) (ok : safe A v s i)
    (same : ∀ M : Image A v, s ∈ M.val → i ∈ M.val) : D.d s ≤ D.d i := by
  obtain ⟨m,hm,eq⟩ := D.witness _ hi
  refine (D.lower _ _ (hm.admissible.cons hs he ok)).trans_eq (Eq.trans ?_ eq)
  exact sum_congr rfl fun M _ => by rw [hit_cons_eq (same M)]

theorem drop (hw : ∀ M, 0 ≤ W M) (hs : s ∈ T) (hi : i ∈ T)
    (he : 0 < x (s,i)) (ok : safe A v s i) {M : Image A v} (hM : s ∈ M.val) :
    D.d s ≤ W M + D.d i := by
  obtain ⟨m,hm,eq⟩ := D.witness _ hi
  refine (D.lower _ _ (hm.admissible.cons hs he ok)).trans ?_
  rw [← eq,← show (∑ N, if M = N then W M else 0) = W M by simp,cost,cost,← sum_add_distrib]
  refine sum_le_sum fun N _ => ?_
  by_cases h : M = N
  · subst N
    rw [ite_eq_left rfl]
    exact (mul_le_of_le_one_right (hw M) (hit_le _ _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (hw _) (hit_nonneg _ _ _)))
  · rw [ite_eq_right h,zero_add,hit_cons_eq (fun h' => (disjoint_left.mp (Image.disjoint h) hM h').elim)]

theorem internal (h : Shores x T A) {M : Image A v} (hs : s ∈ M.val) (hi : i ∈ M.val) :
    D.d s ≤ D.d i := by
  have path := h.strong _ M.priced s hs i hi
  clear hs hi
  induction path with
  | refl => exact le_rfl
  | tail _ e ih =>
    have sub := h.inside _ M.priced
    apply ih.trans (D.step (sub e.1) (sub e.2.1) e.2.2 ?_ ?_)
    · intro R hr hv hit
      exact ((h.central hr hv _ M.mem).resolve_left
        (not_disjoint_iff.mpr ⟨_,e.1,hit⟩)) e.2.1
    · intro N hit
      have eq : M = N := by_contra fun neq => disjoint_left.mp (Image.disjoint neq) e.1 hit
      exact eq ▸ e.2.1

noncomputable def level (M : Image A v) : ℚ := if h : M.val.Nonempty then D.d h.choose else 0

theorem level_eq (h : Shores x T A) {M : Image A v} (hs : s ∈ M.val) :
    D.level M = D.d s := by
  have ne : M.val.Nonempty := ⟨_,hs⟩
  rw [level,dite_eq_left ne]
  exact le_antisymm (D.internal h ne.choose_spec hs) (D.internal h hs ne.choose_spec)

/-- The first drop below the given height. Distances need not be monotone. -/
theorem crossing (h : Shores x T A) (hw : ∀ M, 0 ≤ W M)
    (p : Admissible x T v A s l) {r : ℚ} (hr : 0 < r) (hs : r ≤ D.d s) :
    ∃ M, active (D.level-W) D.level r M ∧ hit M.val s l = 1 := by
  induction l generalizing s with
  | nil =>
    have he : s = v := p.route.walk.2
    subst s
    exact (hr.not_ge (hs.trans (D.at_pivot p.route.start))).elim
  | cons i l ih =>
    rcases le_or_gt r (D.d i) with hi|hi
    · obtain ⟨M,hm,hit'⟩ := ih p.tail hi
      exact ⟨M,hm,le_antisymm (hit_le _ _ _) (hit'.symm.le.trans (hit_cons_le _ _ _ _))⟩
    have mem : ∃ M : Image A v, s ∈ M.val := by
      by_contra! no
      exact hi.not_ge (hs.trans (D.step p.route.start p.route.tail.start p.route.walk.1.rel p.safe
        fun M hm => (no M hm).elim))
    obtain ⟨M,hm⟩ := mem
    have le := D.drop hw p.route.start p.route.tail.start p.route.walk.1.rel p.safe hm
    refine ⟨M,?_,by simp [hit,hm]⟩
    rw [active,Pi.sub_apply,D.level_eq h hm]
    exact ⟨by linarith,hs⟩

end Dist
end ATSP.Local
