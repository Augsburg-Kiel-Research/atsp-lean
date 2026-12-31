/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Transfer
public import ATSP.Scale.Rerouting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Averaging the pivot constraints

The weights of each eliminated pivot depend on the scale data alone.
The affine inequality therefore persists when the pivot vertex is sampled.
The probabilities refer to names chosen for the analysis.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports Finset

variable {α : Type*} [Fintype α] {μ : α → ℚ}

def avg (μ : α → ℚ) (f : α → ℚ) : ℚ := ∑ x, μ x * f x

theorem avg_const (h : Probability μ) (c : ℚ) : avg μ (fun _ => c) = c := by
  rw [avg,← sum_mul,h.total,one_mul]

theorem avg_add (μ f g : α → ℚ) :
    avg μ (fun x => f x + g x) = avg μ f + avg μ g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (μ f g : α → ℚ) :
    avg μ (fun x => f x - g x) = avg μ f - avg μ g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_neg (μ f : α → ℚ) : avg μ (fun x => -f x) = -avg μ f := by
  simp only [avg,mul_neg,sum_neg_distrib]

theorem avg_mul (μ : α → ℚ) (c : ℚ) (f : α → ℚ) :
    avg μ (fun x => c * f x) = c * avg μ f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_div (μ f : α → ℚ) (c : ℚ) :
    avg μ (fun x => f x / c) = avg μ f / c := by
  simp only [avg,div_eq_mul_inv,← mul_assoc,← sum_mul]

theorem avg_mono (h : Probability μ) {f g : α → ℚ} (hf : ∀ x, f x ≤ g x) :
    avg μ f ≤ avg μ g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (h.nn x))

theorem avg_le (h : Probability μ) {f : α → ℚ} {b : ℚ} (hf : ∀ x, f x ≤ b) :
    avg μ f ≤ b := by
  exact (avg_mono h (g := fun _ => b) hf).trans_eq (avg_const h _)

theorem avg_range (h : Probability μ) {f : α → ℚ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avg μ f ∧ avg μ f ≤ 1 := by
  exact ⟨sum_nonneg (fun x _ => mul_nonneg (h.nn x) (hf x).1),avg_le h (fun x => (hf x).2)⟩

def meanArms (μ : α → ℚ) (a : α → Arms) : Arms :=
  ⟨avg μ fun x => (a x).a,avg μ fun x => (a x).b,avg μ fun x => (a x).F,
   avg μ fun x => (a x).J,avg μ fun x => (a x).C,avg μ fun x => (a x).xi⟩

private theorem offset_avg (μ : α → ℚ) (a : α → Arms) (t : Term) :
    avg μ (fun x => t.offset (a x)) = t.offset (meanArms μ a) := by
  cases ht : t.kind <;>
    simp only [Term.offset,Term.bound,ht,meanArms,avg_sub,avg_add,avg_mul]

private theorem terms_avg (μ : α → ℚ) (a : α → Arms) (ts : List Term) :
    avg μ (fun x => (ts.map fun t => (t.weight:ℚ)*t.offset (a x)).sum) =
      (ts.map fun t => (t.weight:ℚ)*t.offset (meanArms μ a)).sum := by
  induction ts with
  | nil => simp [avg]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,avg_add,avg_mul,offset_avg,ih]

theorem affine_avg (h : Probability μ) (a : α → Arms) (w : Pivot) :
    avg μ (fun x => w.affine (a x)) = w.affine (meanArms μ a) := by
  simp only [Pivot.affine,Pivot.fixed,avg_div,avg_add,avg_mul,avg_sub,terms_avg,
    avg_const h,meanArms]

theorem eliminate_average {R : Type*} [Fintype R]
    (h : Probability μ) {a : α → Arms} {y p q : α → R → ℚ} {i j : α → R → ℤ}
    (hs : ∀ x, Hypotheses (y x) (p x) (q x) (i x) (j x) (a x)) (w : CheckedPivot) :
    w.row.affine (meanArms μ a) ≤ 0 := by
  rw [← affine_avg h]
  exact avg_le h fun x => Pivot.eliminate w.verified (hs x)

/-- A deterministic best upper half gives the threshold data without
choosing the band in advance. -/
theorem threshold_of_best {f up lo z x : α → ℚ} {r d g E : ℚ}
    (h : Half up f z r) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hl : ∀ i, 0 ≤ lo i)
    (hx : Best (fun i => up i + lo i) f 1 x)
    (law : gain f lo = d*g) (hg : 0 ≤ g) (hd : d ≤ E) :
    AtThreshold E (gain f x) (2 * gain f z) g (g*(1-r)) r := by
  refine ⟨h.range_r.1,h.range_r.2,h.threshold,mul_comm _ _,?_⟩
  have hh : gain f x ≤ 2 * gain f z/2 + E*(g*(1-r)) + r/2 :=
    (h.lemma_seven hf hl hx law hg hd).1.1
  linarith only [hh]

end ATSP.Certificate.Tour.Table
