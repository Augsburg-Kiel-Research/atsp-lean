/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.ScaleLog
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Ordered finite laws and strict threshold events

A list stores pairs (scale, weight). We keep zero weights, so clipping never
changes the scale coordinates. A prefix test uses strict inequality, in
particular at a scale equal to a threshold.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scale

abbrev Law := List (ℝ × ℝ)

def avg (μ : Law) (f : ℝ → ℝ) : ℝ :=
  (μ.map fun q => q.2 * f q.1).sum

def mass (μ : Law) : ℝ := avg μ (fun _ => 1)
def first (μ : Law) : ℝ := avg μ id
def below (μ : Law) (r : ℝ) (f : ℝ → ℝ) : ℝ := avg μ (fun s => if s < r then f s else 0)
def prob (μ : Law) (r : ℝ) : ℝ := below μ r (fun _ => 1)
def moment (μ : Law) (r : ℝ) : ℝ := below μ r id

structure Block (μ : Law) (a b : ℝ) : Prop where
  range : ∀ p ∈ μ, a ≤ p.1 ∧ p.1 < b ∧ 0 ≤ p.2
  sorted : μ.Pairwise (fun p q => p.1 ≤ q.1)

variable {a b c r M : ℝ} {μ ν : Law}

theorem Block.empty (a b : ℝ) : Block [] a b :=
  ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩

theorem Block.single {s w : ℝ} (ha : a ≤ s) (hb : s < b) (hw : 0 ≤ w) :
    Block [(s,w)] a b := by
  refine ⟨?_, by simp⟩
  rintro p hp
  obtain rfl : p = (s,w) := by simpa using hp
  exact ⟨ha,hb,hw⟩

theorem Block.widen (h : Block μ a b) {l u : ℝ} (hl : l ≤ a) (hu : b ≤ u) : Block μ l u :=
  ⟨fun p hp => ⟨hl.trans (h.range p hp).1, (h.range p hp).2.1.trans_le hu,
    (h.range p hp).2.2⟩, h.sorted⟩

theorem Block.append (h : Block μ a b) (g : Block ν b c) (hab : a ≤ b) (hbc : b ≤ c) :
    Block (μ ++ ν) a c := by
  refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨h.sorted, g.sorted, ?_⟩⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact (h.widen le_rfl hbc).range p hp
    · exact (g.widen hab le_rfl).range p hp
  · exact fun p hp q hq => (h.range p hp).2.1.le.trans (g.range q hq).1

theorem Block.prepend (h : Block μ a b) {w : ℝ} (hab : a < b) (hw : 0 ≤ w) :
    Block ((a,w) :: μ) a b := by
  refine ⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨fun q hq => (h.range q hq).1, h.sorted⟩⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨le_rfl,hab,hw⟩
  · exact h.range p hp

@[simp] theorem avg_nil (f : ℝ → ℝ) : avg [] f = 0 := by simp [avg]

@[simp] theorem avg_cons (p : ℝ × ℝ) (μ : Law) (f : ℝ → ℝ) :
    avg (p :: μ) f = p.2 * f p.1 + avg μ f := by simp [avg]

@[simp] theorem avg_append (μ ν : Law) (f : ℝ → ℝ) :
    avg (μ ++ ν) f = avg μ f + avg ν f := by simp [avg]

theorem avg_add (μ : Law) (f g : ℝ → ℝ) :
    avg μ (fun s => f s + g s) = avg μ f + avg μ g := by
  simp only [avg,mul_add,List.sum_map_add]

theorem avg_sub (μ : Law) (f g : ℝ → ℝ) :
    avg μ (fun s => f s - g s) = avg μ f - avg μ g := by
  induction μ with
  | nil => simp
  | cons p l ih =>
    rw [avg_cons,avg_cons,avg_cons,ih,mul_sub]
    ring

theorem avg_mul (μ : Law) (k : ℝ) (f : ℝ → ℝ) :
    avg μ (fun s => k * f s) = k * avg μ f := by
  induction μ with
  | nil => simp
  | cons p l ih =>
    rw [avg_cons,avg_cons,ih]
    ring

theorem avg_const (μ : Law) (k : ℝ) : avg μ (fun _ => k) = k * mass μ := by
  simpa [mass] using avg_mul μ k (fun _ => 1)

theorem avg_congr {f g : ℝ → ℝ} (h : ∀ p ∈ μ, f p.1 = g p.1) : avg μ f = avg μ g := by
  unfold avg
  exact congrArg List.sum (List.map_congr_left fun p hp => congrArg (p.2 * ·) (h p hp))

theorem Block.avg_mono (h : Block μ a b) {f g : ℝ → ℝ}
    (hh : ∀ s, a ≤ s → s < b → f s ≤ g s) : avg μ f ≤ avg μ g :=
  List.sum_le_sum fun _ hp => mul_le_mul_of_nonneg_left
    (hh _ (h.range _ hp).1 (h.range _ hp).2.1) (h.range _ hp).2.2

theorem Block.avg_nonneg (h : Block μ a b) {f : ℝ → ℝ}
    (hh : ∀ s, a ≤ s → s < b → 0 ≤ f s) : 0 ≤ avg μ f := by
  simpa only [avg_const,zero_mul] using h.avg_mono (f := fun _ => 0) hh

theorem Block.before (h : Block μ a b) (hr : r ≤ a) (f : ℝ → ℝ) : below μ r f = 0 := by
  unfold below
  apply Eq.trans (avg_congr (g := fun _ => 0) ?_)
  · rw [avg_const, zero_mul]
  · exact fun p hp => ite_eq_right (not_lt.mpr <| hr.trans (h.range p hp).1)

theorem Block.after (h : Block μ a b) (hr : b ≤ r) (f : ℝ → ℝ) :
    below μ r f = avg μ f :=
  avg_congr fun p hp => ite_eq_left ((h.range p hp).2.1.trans_le hr)

theorem below_append (μ ν : Law) (r : ℝ) (f : ℝ → ℝ) :
    below (μ ++ ν) r f = below μ r f + below ν r f := avg_append _ _ _

theorem avg_sum {ι : Type*} (S : Finset ι) (μ : Law) (f : ι → ℝ → ℝ) :
    avg μ (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, avg μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avg_const]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, avg_add, ih]

/-- Consume the first M units of mass. No assumption of exact normalization
of the original list is needed. -/
def clip : Law → ℝ → Law
  | [], _ => []
  | (s,w) :: l, M => (s, min M w) :: clip l (max 0 (M-w))

private theorem clip_scales (μ : Law) (M : ℝ) (q : ℝ × ℝ) (hq : q ∈ clip μ M) :
    ∃ p ∈ μ, q.1 = p.1 := by
  induction μ generalizing M with
  | nil => simp [clip] at hq
  | cons p l ih =>
    obtain ⟨s,w⟩ := p
    rw [clip] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨p,hp,e⟩ := ih _ hq
      exact ⟨p,List.mem_cons_of_mem _ hp,e⟩

private theorem Block.tail {p} (h : Block (p :: μ) a b) : Block μ a b :=
  ⟨fun _ hq => h.range _ (List.mem_cons_of_mem _ hq), (List.pairwise_cons.mp h.sorted).2⟩

theorem Block.clip_valid (h : Block μ a b) (hm : 0 ≤ M) : Block (clip μ M) a b := by
  induction μ generalizing M with
  | nil => exact Block.empty _ _
  | cons p l ih =>
    obtain ⟨s,w⟩ := p
    obtain ⟨hs,ht,hw⟩ := h.range _ List.mem_cons_self
    have hg := ih h.tail (le_max_left 0 (M-w))
    rw [clip]
    refine ⟨fun q hq => ?_, List.pairwise_cons.mpr ⟨?_, hg.sorted⟩⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hs,ht,le_min hm hw⟩
      · exact hg.range _ hq
    · intro q hq
      obtain ⟨p,hp,eq⟩ := clip_scales l _ q hq
      exact eq.symm ▸ (List.pairwise_cons.mp h.sorted).1 p hp

theorem Block.avg_clip_le (h : Block μ a b) {f : ℝ → ℝ}
    (hf : ∀ s, a ≤ s → s < b → 0 ≤ f s) (M : ℝ) :
    avg (clip μ M) f ≤ avg μ f := by
  induction μ generalizing M with
  | nil => simp [clip]
  | cons p l ih =>
    obtain ⟨s,w⟩ := p
    obtain ⟨hs,ht,_⟩ := h.range _ List.mem_cons_self
    rw [clip,avg_cons,avg_cons]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf s hs ht))
      (ih h.tail _)

private theorem split_min {u : ℝ} (nn : 0 ≤ u) (M w : ℝ) :
    min M w + min (max 0 (M-w)) u = min M (w+u) := by
  rcases le_total M w with hw | hw
  · rw [min_eq_left hw, max_eq_left (sub_nonpos.mpr hw), min_eq_left nn, add_zero,
      min_eq_left (hw.trans (le_add_of_nonneg_right nn))]
  · rw [min_eq_right hw, max_eq_right (sub_nonneg.mpr hw)]
    rcases le_total (M-w) u with hl | hl
    · rw [min_eq_left hl, min_eq_left (by linarith : M ≤ w + u)]
      ring
    · rw [min_eq_right hl, min_eq_right (by linarith : w + u ≤ M)]

theorem Block.mass_clip (h : Block μ a b) (hm : 0 ≤ M) :
    mass (clip μ M) = min M (mass μ) := by
  induction μ generalizing M with
  | nil => simp [clip,mass,hm]
  | cons p l ih =>
    obtain ⟨s,w⟩ := p
    have ht := ih h.tail (le_max_left 0 (M-w))
    have nn : 0 ≤ mass l := h.tail.avg_nonneg (fun _ _ _ => zero_le_one)
    rw [mass,clip,avg_cons,mass,avg_cons]
    change min M w * 1 + mass _ = min M (w * 1 + mass _)
    rw [ht,mul_one,mul_one]
    exact split_min nn M w

private theorem before_all {μ : Law} (h : ∀ p ∈ μ, r ≤ p.1) : prob μ r = 0 := by
  unfold prob below
  apply Eq.trans (avg_congr (g := fun _ => 0) ?_)
  · rw [avg_const, zero_mul]
  · exact fun p hp => ite_eq_right (not_lt.mpr <| h p hp)

theorem Block.prob_clip (h : Block μ a b) (hm : 0 ≤ M) (r : ℝ) :
    prob (clip μ M) r = min M (prob μ r) := by
  induction μ generalizing M with
  | nil => simp [clip,prob,below,hm]
  | cons p l ih =>
    obtain ⟨s,w⟩ := p
    by_cases hs : s < r
    · have ht := ih h.tail (le_max_left 0 (M-w))
      have nn : 0 ≤ prob l r := h.tail.avg_nonneg
        (f := fun s => if s < r then 1 else 0) (fun _ _ _ => by split <;> simp)
      rw [prob,clip,below,avg_cons,prob,below,avg_cons]
      change min M w * (if s < r then 1 else 0) + prob _ r =
        min M (w * (if s < r then 1 else 0) + prob l r)
      rw [ite_eq_left hs,ht,mul_one,mul_one]
      exact split_min nn M w
    · have low : ∀ p ∈ ((s,w)::l), r ≤ p.1 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact le_of_not_gt hs
        · exact (le_of_not_gt hs).trans ((List.pairwise_cons.mp h.sorted).1 p hp)
      rw [before_all (μ := clip _ _) ?_, before_all low, min_eq_right hm]
      intro q hq
      obtain ⟨p,hp,eq⟩ := clip_scales _ _ _ hq
      exact eq.symm ▸ low p hp


/-- If the observable lies in [0,1], clipping discards at most the discarded
mass in the observable's expectation. -/
theorem Block.clip_loss (h : Block μ a b) {f : ℝ → ℝ}
    (hf : ∀ s, a ≤ s → s < b → f s ≤ 1) (M : ℝ) :
    avg μ f - avg (clip μ M) f ≤ mass μ - mass (clip μ M) := by
  have he := h.avg_clip_le (f := fun s => 1 - f s)
    (fun s hs ht => sub_nonneg.mpr (hf s hs ht)) M
  rw [avg_sub, avg_sub] at he
  unfold mass
  linarith only [he]

/-- At least one of the tested scales has value no larger than the mean. -/
theorem Block.exists_le (h : Block μ a b) (hm : mass μ = 1) (f : ℝ → ℝ) :
    ∃ p ∈ μ, f p.1 ≤ avg μ f := by
  classical
  have ne : μ.toFinset.Nonempty := by
    cases μ with
    | nil => simp [mass] at hm
    | cons p l => exact ⟨p,List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image _ (fun p => f p.1) ne
  refine ⟨p,List.mem_toFinset.mp hp,?_⟩
  have he : avg μ (fun _ => f p.1) ≤ avg μ f :=
    List.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (hmin q (List.mem_toFinset.mpr hq)) (h.range q hq).2.2
  rwa [avg_const,hm,mul_one] at he

end ATSP.Scale
