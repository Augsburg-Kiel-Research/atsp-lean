/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Paths
public import ATSP.Path.Trials
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact trial scores and weighted-median portions

All operations take an explicit list of positive port labels. The
calculation at a tie uses the same multiplier for all labels with that
cost. The score therefore agrees with the actual portion payment.
-/

@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path

variable {F A : Type*} {L : List F}

def maximize (full : ∀ i, i ∈ L) (ne : Nonempty F) (f : F → ℚ) : F :=
  (Paths.choose (fun i => -f i) L).get (by
    obtain ⟨i⟩ := ne
    obtain ⟨j,h,_⟩ := Paths.best (fun i => -f i) (full i)
    rw [h]; rfl)

theorem maximize_spec (full : ∀ i, i ∈ L) (ne : Nonempty F) (f : F → ℚ) (i : F) :
    f i ≤ f (maximize full ne f) := by
  obtain ⟨j,h,le⟩ := Paths.best (fun i => -f i) (full i)
  have he : maximize full ne f = j := by simp [maximize,h]
  rw [he]
  exact neg_le_neg_iff.mp le

variable [DecidableEq F]

def measure (L : List F) (q : F → ℚ) (p : F → Prop) [DecidablePred p] :=
  ∑ j ∈ L.toFinset, if p j then q j else 0

def testMedian (L : List F) (q c : F → ℚ) (i : F) :=
  decide (1 / 2 ≤ measure L q (fun j => c j ≤ c i) ∧
    measure L q (fun j => c j < c i) < 1 / 2)

def median (L : List F) (q c : F → ℚ) :=
  ((L.find? (testMedian L q c)).map c).getD 0

def portions (L : List F) (q c : F → ℚ) (b : ℚ) :=
  let lo := measure L q (fun j => c j < b)
  let hi := measure L q (fun j => c j ≤ b)
  let g := (1 - 2*lo) / (hi - lo)
  fun j => (2 - g) * (if c j < b then q j else 0) +
    g * (if c j ≤ b then q j else 0)

def trialCost (L : List F) (q c : F → ℚ) (b : ℚ) :=
  b - 2 * ∑ j ∈ L.toFinset, q j * max 0 (b - c j)

variable [Fintype F] {Q : Ports A F} {c : F → ℚ}

theorem set_eq (full : ∀ i, i ∈ L) : L.toFinset = univ :=
  eq_univ_of_forall (fun i => List.mem_toFinset.mpr (full i))

theorem testMedian_iff (full : ∀ i, i ∈ L) (j : F) :
    testMedian L Q.mass c j ↔ Median Q c (c j) := by
  rw [testMedian,decide_eq_true_eq]
  simp only [measure,set_eq full]
  change 1 / 2 ≤ cdf Q c (c j) ∧ below Q c (c j) < 1 / 2 ↔ _
  refine ⟨fun h => ⟨h.1,fun a ha => ?_,h.2,j,rfl⟩,fun h => ⟨h.level,h.strict⟩⟩
  apply le_of_not_gt
  intro lt
  apply h.2.not_ge
  refine ha.trans (sum_le_sum fun i _ => ?_)
  by_cases hi : c i ≤ a
  · rw [ite_eq_left hi,ite_eq_left (hi.trans_lt lt)]
  rw [ite_eq_right hi]
  split
  · exact Q.nonneg _
  · exact le_rfl

theorem median_spec (full : ∀ i, i ∈ L) (Q : Ports A F) (c : F → ℚ) :
    Median Q c (median L Q.mass c) := by
  unfold median
  cases h : L.find? (testMedian L Q.mass c) with
  | none =>
    obtain ⟨b,hb⟩ := median_exists Q c
    obtain ⟨j,rfl⟩ := hb.attained
    exact (List.find?_eq_none.mp h j (full j) ((testMedian_iff full j).mpr hb)).elim
  | some j => exact (testMedian_iff full j).mp (List.find?_some h)

theorem portions_spec (full : ∀ i, i ∈ L) {b : ℚ} (h : Median Q c b) :
    SortedPortions Q c b (portions L Q.mass c b) := by
  let lo := below Q c b
  let hi := cdf Q c b
  have hlo : lo < 1 / 2 := h.strict
  have hhi : 1 / 2 ≤ hi := h.level
  have hp : 0 < hi - lo := sub_pos.mpr (hlo.trans_le hhi)
  let g := (1 - 2 * lo) / (hi - lo)
  have hg : 0 ≤ g := div_nonneg (by linarith) hp.le
  have hg' : g ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have he : g * (hi - lo) = 1 - 2 * lo := div_mul_cancel₀ _ hp.ne'
  let y (j : F) := (2 - g) * (if c j < b then Q.mass j else 0) +
    g * (if c j ≤ b then Q.mass j else 0)
  have eq (j : F) : y j = if c j < b then 2 * Q.mass j else
      if c j = b then g * Q.mass j else 0 := by
    rcases lt_trichotomy (c j) b with hj|hj|hj
    · simp [y,hj,hj.le]; ring
    · simp [y,hj]
    · simp [y,not_lt_of_ge hj.le,hj.ne',hj.not_ge]
  rw [show portions L Q.mass c b = y by simp only [portions,measure,set_eq full]; rfl]
  refine ⟨⟨fun j => ?_,fun j => ?_,?_⟩,fun j hj => ?_,fun j hj => ?_⟩
  · rw [eq]
    split_ifs
    · exact mul_nonneg (by decide) (Q.nonneg _)
    · exact mul_nonneg hg (Q.nonneg _)
    · exact le_rfl
  · rw [eq]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right hg' (Q.nonneg _)
    · exact mul_nonneg (by decide) (Q.nonneg _)
  · simp only [y,sum_add_distrib,← mul_sum]
    change (2 - g) * lo + g * hi = 1
    linarith
  · rw [eq,ite_eq_left hj]
  · rw [eq,ite_eq_right (not_lt_of_ge hj.le),ite_eq_right hj.ne']

/-- A trial record stores data only. This avoids evaluating the finite
instance of a type defined by a specification of reachability. -/
structure TrialData (F A : Type*) where
  b : F → ℚ
  y : F → F → ℚ
  label : F
  stop : A

def bestTrial (full : ∀ i, i ∈ L) {U : List A} (allA : ∀ a, a ∈ U)
    (ne : Nonempty F) (loc : F → A) (q : F → ℚ)
    (d : DirectedMetric A) (l : F → ℚ) (h : A → ℚ) (K G : ℚ) : TrialData F A :=
  let w := fun i j => d.cost (loc j) (loc i) + l j
  let b := fun i => median L q (w i)
  let value := fun p : F × A =>
    K * d.cost (loc p.1) p.2 + (K + 1) * (h (loc p.1) + h p.2) -
    trialCost L q (w p.1) (b p.1) - G
  have hf : ∀ i : F × A, i ∈ L ×ˢ U :=
    fun i => List.mem_product.mpr ⟨full i.1,allA i.2⟩
  have hn : Nonempty (F × A) := by obtain ⟨i⟩ := ne; exact ⟨i,loc i⟩
  let k := maximize hf hn value
  ⟨b,fun i => portions L q (w i) (b i),k.1,k.2⟩

def TrialData.Good (w : TrialData F A) (Q : Ports A F) (d : DirectedMetric A)
    (l : F → ℚ) (h : A → ℚ) (K G : ℚ) : Prop :=
  Medians Q d l w.b ∧
  (∀ i, SortedPortions Q (trial Q d l i) (w.b i) (w.y i)) ∧
  ∀ i a, score Q d l w.b h K G i a ≤ score Q d l w.b h K G w.label w.stop

theorem bestTrial_spec (full : ∀ i, i ∈ L) {U : List A} (allA : ∀ a, a ∈ U)
    (Q : Ports A F) (d : DirectedMetric A) (l : F → ℚ) (h : A → ℚ) (K G : ℚ) :
    (bestTrial full allA Q.nonempty Q.loc Q.mass d l h K G).Good Q d l h K G := by
  let w := trial Q d l
  let b := fun i => median L Q.mass (w i)
  let value := fun p : F × A =>
    K * d.cost (Q.loc p.1) p.2 + (K + 1) * (h (Q.loc p.1) + h p.2) -
    trialCost L Q.mass (w p.1) (b p.1) - G
  have hf : ∀ i : F × A, i ∈ L ×ˢ U :=
    fun i => List.mem_product.mpr ⟨full i.1,allA i.2⟩
  have hn : Nonempty (F × A) := by obtain ⟨i⟩ := Q.nonempty; exact ⟨i,Q.loc i⟩
  let k := maximize hf hn value
  have hm : Medians Q d l b := fun j => median_spec full Q (w j)
  refine ⟨hm,fun j => portions_spec full (hm j),?_⟩
  intro i a
  have eq (p : F × A) : value p = score Q d l b h K G p.1 p.2 := by
    simp only [value,trialCost,set_eq full]; rfl
  exact (eq (i,a)).symm.trans_le ((maximize_spec hf hn value (i,a)).trans_eq (eq k))

end ATSP.Runtime.Return
