/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Constructing the three local optimizing selectors

Try each distinct gain as the threshold. Only the capacities strictly
above and tied at the threshold enter the test. The tied labels receive
a common fraction, with rational division also handling zero tied mass.
-/

@[expose] public section
namespace ATSP.Runtime.Decision
open Finset ATSP.Scale.Ports ATSP.Certificate.Tour ATSP.Certificate.Tour.Table

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}

namespace Greedy

def above (cap f : I → ℚ) (r : ℚ) (i : I) := if r < f i then cap i else 0
def tied (cap f : I → ℚ) (r : ℚ) (i : I) := if r = f i then cap i else 0

def thresholds (cap f : I → ℚ) (m : ℚ) :=
  (univ.image f).filter fun r => (∑ i, above cap f r i) ≤ m ∧
    m ≤ (∑ i, above cap f r i) + ∑ i, tied cap f r i

def threshold (cap f : I → ℚ) (m : ℚ) :=
  if h : (thresholds cap f m).Nonempty then (thresholds cap f m).max' h else 0

def fraction (cap f : I → ℚ) (m r : ℚ) :=
  (m - ∑ i, above cap f r i) / ∑ i, tied cap f r i

def select (cap f : I → ℚ) (m : ℚ) :=
  let r := threshold cap f m
  let θ := fraction cap f m r
  fun i => above cap f r i + θ * tied cap f r i

theorem count (cap f : I → ℚ) (m : ℚ) : (thresholds cap f m).card ≤ Fintype.card I :=
  (card_le_card (filter_subset _ _)).trans (card_image_le.trans (card_univ.le))

variable {cap f : I → ℚ} {m : ℚ} (hc : ∀ i, 0 ≤ cap i)
    (hp : 0 < m) (hm : m ≤ ∑ i, cap i)
include hc hp hm

theorem member (f : I → ℚ) : threshold cap f m ∈ thresholds cap f m := by
  obtain ⟨z,hz,r,θ,⟨j,hj⟩,ht,hu,he⟩ := exists_best cap f hc hp hm
  have hh (i : I) : above cap f r i ≤ z i ∧ z i ≤ above cap f r i + tied cap f r i := by
    rw [he,above,tied]
    by_cases h : r < f i
    · simp [h,h.ne]
    by_cases he : r = f i
    · simp only [ite_eq_right h,ite_eq_left he,zero_add]
      exact ⟨mul_nonneg ht (hc i),mul_le_of_le_one_left (hc i) hu⟩
    simp [h,he]
  have hn : (thresholds cap f m).Nonempty := by
    refine ⟨r,mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,hj.symm⟩,
      (sum_le_sum (fun i _ => (hh i).1)).trans_eq hz.mass,?_⟩⟩
    rw [← sum_add_distrib]
    exact hz.mass.symm.le.trans (sum_le_sum (fun i _ => (hh i).2))
  rw [threshold,dite_eq_left hn]
  exact max'_mem _ _

theorem correct (f : I → ℚ) :
    let r := threshold cap f m
    let x := select cap f m
    Best cap f m x ∧ (∃ i, f i = r) ∧
      (∀ i, r < f i → x i = cap i) ∧ (∀ i, f i < r → x i = 0) := by
  intro r x
  let a := ∑ i, above cap f r i
  let b := ∑ i, tied cap f r i
  let θ := fraction cap f m r
  obtain ⟨hmem,hlo,hhi⟩ := mem_filter.mp (member hc hp hm f)
  change a ≤ m at hlo
  change m ≤ a + b at hhi
  have frac : 0 ≤ θ ∧ θ ≤ 1 ∧ a + θ*b = m := by
    change 0 ≤ (m-a)/b ∧ (m-a)/b ≤ 1 ∧ a + (m-a)/b*b = m
    by_cases hb : b = 0
    · have ha : a = m := le_antisymm hlo (by simpa [hb] using hhi)
      simp [hb,ha]
    have hpos : 0 < b := lt_of_le_of_ne (by linarith only [hlo,hhi]) (Ne.symm hb)
    refine ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le,(div_le_one hpos).mpr (by linarith),?_⟩
    rw [div_mul_cancel₀ _ hb,add_sub_cancel]
  have full (i) (h : r < f i) : x i = cap i := by
    change above cap f r i + θ * tied cap f r i = cap i
    simp [above,tied,h,h.ne]
  have skip (i) (h : f i < r) : x i = 0 := by
    change above cap f r i + θ * tied cap f r i = 0
    simp [above,tied,h.not_gt,h.ne']
  have hx (i) : 0 ≤ x i ∧ x i ≤ cap i := by
    rcases lt_trichotomy r (f i) with h|h|h
    · rw [full i h]; exact ⟨hc i,le_rfl⟩
    · change 0 ≤ above cap f r i + θ * tied cap f r i ∧
        above cap f r i + θ * tied cap f r i ≤ cap i
      simp only [above,tied,ite_eq_right h.not_lt,ite_eq_left h,zero_add]
      exact ⟨mul_nonneg frac.1 (hc i),mul_le_of_le_one_left (hc i) frac.2.1⟩
    · rw [skip i h]; exact ⟨le_rfl,hc i⟩
  have sm : ∑ i, x i = m := by
    change ∑ i, (above cap f r i + θ * tied cap f r i) = m
    rw [sum_add_distrib,← mul_sum]
    exact frac.2.2
  obtain ⟨j,_,hj⟩ := mem_image.mp hmem
  refine ⟨⟨⟨hx,sm⟩,?_⟩,⟨j,hj⟩,full,skip⟩
  intro z hz
  have shift (i) : (f i - r) * z i ≤ (f i - r) * x i := by
    rcases lt_trichotomy r (f i) with h|h|h
    · rw [full i h]
      exact mul_le_mul_of_nonneg_left (hz.range i).2 (sub_nonneg.mpr h.le)
    · simp [h]
    · rw [skip i h,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (hz.range i).1
  have sum := sum_le_sum (s := univ) (fun i _ => shift i)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hz.mass,sm] at sum
  exact (sub_le_sub_iff_right _).mp sum

end Greedy

def optimum (hs : Bounds s) (L : Labels I V s) (f : V → ℚ)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) : L.Optimum f :=
  ⟨Greedy.select L.total (L.arm f) 1,Greedy.select L.up (L.arm f) (1/2),
    Greedy.threshold L.up (L.arm f) (1/2),
    (Greedy.correct L.total_nn zero_lt_one L.unit (L.arm f)).1,by
      obtain ⟨hz,⟨i,hi⟩,full,skip⟩ :=
        Greedy.correct L.up_nn (by norm_num : (0:ℚ) < 1/2) (L.upper_mass hs) (L.arm f)
      exact ⟨hz,hi ▸ hf (L.loc i),full,skip⟩⟩

def model (hs : Bounds s) (L : Labels I V s) (R : Labels O V s) (G : Geometry V) :
    Model L R G :=
  ⟨fun v => optimum hs L _ (G.r_range v),fun v => optimum hs R _ (G.t_range v),
    fun v => optimum hs L _ (G.t_range v)⟩

end ATSP.Runtime.Decision
