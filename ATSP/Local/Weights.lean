/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Crossing
public import ATSP.Certificate.Tour.Elimination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Grouping the common prices in Appendix B by maximal image -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Certificate.Tour

abbrev View (V : Type*) := Finset V → ℚ

variable {V : Type*} [DecidableEq V] {T R : Finset V} {v i s : V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {H : View V}

def see (s : V) (l : List V) : View V := fun R => hit R s l
def central (v : V) : View V := fun R => if v ∈ R then 1 else 0
def virtual (v : V) (H : View V) : View V := fun R => if v ∈ R then 1/2 else H R

omit [DecidableEq V] in
def weighted (Y : A → ℚ) (H : View V) : ℚ := ∑ R : A, Y R * H R.val

def common (Y : A → ℚ) (v : V) (H L : View V) : ℚ :=
  ∑ R : A, if v ∈ R.val then 0 else Y R * H R.val * L R.val

def imageWeight (Y : A → ℚ) (H : View V) (M : Image A v) : ℚ :=
  ∑ R : A, if R.val ⊆ M.val then Y R * H R.val else 0

def Covers (v : V) (A : Finset (Finset V)) (H : View V) : Prop :=
  ∀ R ∈ A, v ∈ R → H R = 1

theorem imageWeight_nn (hy : ∀ R, 0 ≤ Y R) (hn : ∀ R, 0 ≤ H R) (M : Image A v) :
    0 ≤ imageWeight Y H M := by
  refine sum_nonneg fun R _ => ?_
  split
  · exact mul_nonneg (hy _) (hn _)
  · exact le_rfl

theorem see_covers {l : List V} (h : Route x T s v l) (A : Finset (Finset V)) :
    Covers v A (see s l) :=
  fun _ _ hr => ite_eq_right (not_disjoint_iff.mpr
    ⟨_,List.mem_toFinset.mpr (List.mem_of_getLast? h.last),hr⟩)

theorem weighted_virtual (hh : Covers v A H) (Y : A → ℚ) :
    weighted Y (virtual v H) = weighted Y H - weighted Y (central v)/2 := by
  unfold weighted
  rw [div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun R _ => ?_
  by_cases hv : v ∈ R.val
  · simp [virtual,central,hv,hh _ R.property hv]
    ring
  · simp [virtual,central,hv]

variable (h : Shores x T A) (he : ∀ R ∈ A, R.Nonempty)

private theorem regroup (Y : A → ℚ) (H : View V) (g : Image A v → ℚ) :
    (∑ M, imageWeight Y H M * g M) =
      ∑ R : A, ∑ M, if R.val ⊆ M.val then Y R * H R.val * g M else 0 := by
  simp only [imageWeight,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]

include h he

private theorem owner (R : A) (hv : v ∉ R.val) :
    ∃ M : Image A v, ∀ N : Image A v, R.val ⊆ N.val ↔ M = N := by
  obtain ⟨M,sub⟩ := image_exists h (mem_filter.mpr ⟨R.property,hv⟩)
  obtain ⟨i,hi⟩ := he R.val R.property
  refine ⟨M,fun N => ⟨fun hn => ?_,fun eq => eq ▸ sub⟩⟩
  exact by_contra fun neq => disjoint_left.mp (Image.disjoint neq) (sub hi) (hn hi)

theorem sum_imageWeight (hh : Covers v A H) (Y : A → ℚ) :
    (∑ M : Image A v, imageWeight Y H M) = weighted Y H - weighted Y (central v) := by
  have eq := regroup Y H (fun _ : Image A v => 1)
  simp only [mul_one] at eq
  rw [eq,weighted,weighted,← sum_sub_distrib]
  refine sum_congr rfl fun R _ => ?_
  by_cases hv : v ∈ R.val
  · have no : ∀ M : Image A v, ¬ R.val ⊆ M.val := fun M sub => M.misses (sub hv)
    simp [no,central,hv,hh _ R.property hv]
  obtain ⟨M,hm⟩ := owner h he R hv
  simp [hm,central,hv]

theorem common_le (hy : ∀ R, 0 ≤ Y R) (hn : ∀ R, 0 ≤ H R) (v s : V) (l : List V) :
    common Y v H (see s l) ≤ cost (v := v) (imageWeight Y H) s l := by
  unfold cost
  rw [regroup]
  refine sum_le_sum fun R _ => ?_
  by_cases hv : v ∈ R.val
  · have no : ∀ M : Image A v, ¬ R.val ⊆ M.val := fun M sub => M.misses (sub hv)
    simp [no,hv]
  obtain ⟨M,hm⟩ := owner h he R hv
  simp only [hm,ite_eq_right hv,sum_ite_eq,mem_univ,ite_true]
  exact mul_le_mul_of_nonneg_left (hit_mono ((hm M).mpr rfl) _ _) (mul_nonneg (hy _) (hn _))

theorem discount_le (hy : ∀ R, 0 ≤ Y R) (hn : ∀ R, 0 ≤ H R) {Q : View V}
    (mono : ∀ R M, R ⊆ M → Q R ≤ Q M) {c : ℚ} (hc : 0 ≤ c) (v : V) :
    common Y v H (fun R => phi c (Q R)) ≤
      ∑ M : Image A v, imageWeight Y H M * phi c (Q M.val) := by
  rw [regroup]
  refine sum_le_sum fun R _ => ?_
  by_cases hv : v ∈ R.val
  · have no : ∀ M : Image A v, ¬ R.val ⊆ M.val := fun M sub => M.misses (sub hv)
    simp [no,hv]
  obtain ⟨M,hm⟩ := owner h he R hv
  simp only [hm,ite_eq_right hv,sum_ite_eq,mem_univ,ite_true]
  exact mul_le_mul_of_nonneg_left (phi_mono hc (mono _ _ ((hm M).mpr rfl)))
    (mul_nonneg (hy _) (hn _))

end ATSP.Local
