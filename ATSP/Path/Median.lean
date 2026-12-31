/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Arms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing return portions by a weighted median

Equation (34) minimizes over a unit of mass with twice the original
capacity on each label. Ties at the median are filled in proportion to
their masses. No positivity is required of the costs.
-/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V F : Type*} [Fintype F]

/-- Same distribution, with each label serving as its own location. -/
def Ports.law (Q : Ports V F) : Ports F F := ⟨id,Q.mass,Q.nonneg,Q.unit⟩

variable (Q : Ports V F)

def cdf (c : F → ℚ) (a : ℚ) := ∑ j, if c j ≤ a then Q.mass j else 0

def below (c : F → ℚ) (a : ℚ) := ∑ j, if c j < a then Q.mass j else 0

structure Median (c : F → ℚ) (b : ℚ) : Prop where
  level : 1 / 2 ≤ cdf Q c b
  first : ∀ a, 1 / 2 ≤ cdf Q c a → b ≤ a
  strict : below Q c b < 1 / 2
  attained : ∃ j, c j = b

theorem median_exists (c : F → ℚ) : ∃ b, Median Q c b := by
  let : Nonempty F := Q.nonempty
  obtain ⟨k,_,htop⟩ := exists_max_image univ c univ_nonempty
  let U := univ.filter (fun j => 1 / 2 ≤ cdf Q c (c j))
  have hk : k ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have he : cdf Q c (c k) = 1 :=
      (sum_congr rfl fun j _ => ite_eq_left (htop j (mem_univ _))).trans Q.unit
    rw [he]; linarith
  obtain ⟨i,hi,hmin⟩ := exists_min_image U c ⟨k,hk⟩
  have hs : below Q c (c i) < 1 / 2 := by
    by_contra! h
    let T := univ.filter (fun j => c j < c i)
    have ht : T.Nonempty := by
      by_contra! he
      have eq : below Q c (c i) = 0 := by
        rw [below,← sum_filter]
        change ∑ j ∈ T, Q.mass j = 0
        rw [he,sum_empty]
      linarith
    obtain ⟨m,hm,hmax⟩ := exists_max_image T c ht
    have hle : below Q c (c i) ≤ cdf Q c (c m) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : c j < c i
      · rw [ite_eq_left hj,ite_eq_left (hmax _ (mem_filter.mpr ⟨mem_univ _,hj⟩))]
      rw [ite_eq_right hj]
      split
      · exact Q.nonneg j
      · exact le_rfl
    exact (mem_filter.mp hm).2.not_ge (hmin m (mem_filter.mpr ⟨mem_univ _,h.trans hle⟩))
  refine ⟨c i,(mem_filter.mp hi).2,fun a ha => ?_,hs,i,rfl⟩
  by_contra! h
  have he : cdf Q c a ≤ below Q c (c i) := by
    refine sum_le_sum fun j _ => ?_
    by_cases hj : c j ≤ a
    · rw [ite_eq_left hj,ite_eq_left (hj.trans_lt h)]
    rw [ite_eq_right hj]
    split
    · exact Q.nonneg j
    · exact le_rfl
  exact hs.not_ge (ha.trans he)

variable {Q} {c c' : F → ℚ} {b b' : ℚ}

theorem Median.shift_le (h : Median Q c b) (h' : Median Q c' b') {k : ℚ}
    (hk : ∀ j, c j ≤ c' j + k) : b ≤ b' + k := by
  apply h.first
  refine h'.level.trans (sum_le_sum fun j _ => ?_)
  by_cases hj : c' j ≤ b'
  · rw [ite_eq_left hj,ite_eq_left ((hk j).trans (add_le_add_left hj _))]
  rw [ite_eq_right hj]
  split
  · exact Q.nonneg _
  · exact le_rfl

structure Portions (Q : Ports V F) (y : F → ℚ) : Prop where
  nonneg : ∀ j, 0 ≤ y j
  capacity : ∀ j, y j ≤ 2 * Q.mass j
  unit : ∑ j, y j = 1

structure SortedPortions (Q : Ports V F) (c : F → ℚ) (b : ℚ) (y : F → ℚ)
    : Prop extends Portions Q y where
  fill : ∀ j, c j < b → y j = 2 * Q.mass j
  empty : ∀ j, b < c j → y j = 0

theorem Median.fill (h : Median Q c b) : ∃ y, SortedPortions Q c b y := by
  let L := below Q c b
  let U := cdf Q c b
  have hlo : L < 1 / 2 := h.strict
  have hhi : 1 / 2 ≤ U := h.level
  have hp : 0 < U - L := sub_pos.mpr (hlo.trans_le hhi)
  let t := (1 - 2 * L) / (U - L)
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht' : t ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have he : t * (U - L) = 1 - 2 * L := div_mul_cancel₀ _ hp.ne'
  let y (j : F) := (2 - t) * (if c j < b then Q.mass j else 0) +
    t * (if c j ≤ b then Q.mass j else 0)
  have eq (j : F) : y j = if c j < b then 2 * Q.mass j else
      if c j = b then t * Q.mass j else 0 := by
    rcases lt_trichotomy (c j) b with hj|hj|hj
    · simp [y,hj,hj.le]; ring
    · simp [y,hj]
    · simp [y,not_lt_of_ge hj.le,hj.ne',hj.not_ge]
  refine ⟨y,⟨fun j => ?_,fun j => ?_,?_⟩,fun j hj => ?_,fun j hj => ?_⟩
  · rw [eq]
    split_ifs
    · exact mul_nonneg (by decide) (Q.nonneg _)
    · exact mul_nonneg ht (Q.nonneg _)
    · exact le_rfl
  · rw [eq]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right ht' (Q.nonneg _)
    · exact mul_nonneg (by decide) (Q.nonneg _)
  · simp only [y,sum_add_distrib,← mul_sum]
    change (2 - t) * L + t * U = 1
    linarith
  · rw [eq,ite_eq_left hj]
  · rw [eq,ite_eq_right (not_lt_of_ge hj.le),ite_eq_right hj.ne']

def medianCost (Q : Ports V F) (c : F → ℚ) (b : ℚ) :=
  b - 2 * Q.law.mean (fun j => max 0 (b - c j))

theorem Portions.lower {y : F → ℚ} (h : Portions Q y) (c : F → ℚ) (b : ℚ) :
    medianCost Q c b ≤ ∑ j, y j * c j := by
  have he : b = ∑ j, y j * b := by rw [← sum_mul,h.unit,one_mul]
  rw [medianCost,Ports.mean,mul_sum]
  conv => lhs; lhs; rw [he]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  change y j * b - 2 * (Q.mass j * max 0 (b - c j)) ≤ _
  linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (b - c j)) (h.nonneg j),
    mul_le_mul_of_nonneg_right (h.capacity j) (le_max_left 0 (b - c j))]

/-- Equation (39), together with optimality among every feasible y. -/
theorem SortedPortions.cost {y : F → ℚ} (h : SortedPortions Q c b y) :
    (∑ j, y j * c j) = medianCost Q c b ∧
    ∀ z, Portions Q z → (∑ j, y j * c j) ≤ ∑ j, z j * c j := by
  suffices hh : (∑ j, y j * c j) = medianCost Q c b from
    ⟨hh,fun _ hz => hh.trans_le (hz.lower c b)⟩
  have he : b = ∑ j, y j * b := by rw [← sum_mul,h.unit,one_mul]
  rw [medianCost,Ports.mean,mul_sum]
  conv => rhs; lhs; rw [he]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  change _ = y j * b - 2 * (Q.mass j * max 0 (b - c j))
  rcases lt_trichotomy (c j) b with hj|hj|hj
  · rw [max_eq_right (sub_nonneg.mpr hj.le),h.fill j hj]
    ring
  · simp [hj]
  · simp [h.empty j hj,max_eq_left (sub_nonpos.mpr hj.le)]

end ATSP.Path
