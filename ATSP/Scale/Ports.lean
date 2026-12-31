/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Average
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fractional selections of port labels and equation (8)

An optimal selection saturates the labels above a threshold and uses a
common fraction on the labels tied at that threshold. The proof works over
both the rationals and the reals. Labels at the same vertex need not have
the same capacities.
-/

@[expose] public section
namespace ATSP.Scale.Ports

open Finset
variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def gain (f x : ι → K) : K := ∑ i, f i * x i

structure Selection (cap : ι → K) (m : K) (x : ι → K) : Prop where
  range : ∀ i, 0 ≤ x i ∧ x i ≤ cap i
  mass : ∑ i, x i = m

structure Best (cap f : ι → K) (m : K) (x : ι → K) : Prop extends Selection cap m x where
  optimal : ∀ z, Selection cap m z → gain f z ≤ gain f x

variable {cap f x z : ι → K} {m : K}

omit [IsStrictOrderedRing K] in
private theorem choose_threshold (cap f : ι → K) (hp : 0 < m) (hm : m ≤ ∑ i, cap i) :
    ∃ r : K, (∃ i, r = f i) ∧ (∑ i, if r < f i then cap i else 0) ≤ m ∧
      m ≤ ∑ i, if r ≤ f i then cap i else 0 := by
  classical
  have ne : (univ : Finset ι).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hm
    exact hp.not_ge hm
  obtain ⟨i,hi,hmin⟩ := exists_min_image univ f ne
  let eligible := univ.filter (fun j => m ≤ ∑ k, if f j ≤ f k then cap k else 0)
  have he : i ∈ eligible := by
    refine mem_filter.mpr ⟨hi,?_⟩
    exact hm.trans_eq (sum_congr rfl fun k hk => (ite_eq_left (hmin k hk)).symm)
  obtain ⟨j,hj,hmax⟩ := exists_max_image eligible f ⟨i,he⟩
  refine ⟨f j, ⟨j,rfl⟩, ?_, (mem_filter.mp hj).2⟩
  by_contra! h
  let H := univ.filter (fun k => f j < f k)
  have hH : H.Nonempty := by
    by_contra hn
    have hz : ∀ k, ¬ f j < f k :=
      fun k hk => hn ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
    simp [hz] at h
    exact hp.asymm h
  obtain ⟨b,hb,hbmin⟩ := exists_min_image H f hH
  have hb' := (mem_filter.mp hb).2
  have hbE : b ∈ eligible := by
    refine mem_filter.mpr ⟨mem_univ _,h.le.trans_eq ?_⟩
    refine sum_congr rfl fun k hk => ?_
    have iff : f j < f k ↔ f b ≤ f k :=
      ⟨fun h => hbmin k (mem_filter.mpr ⟨hk,h⟩), fun hl => hb'.trans_le hl⟩
    simp only [iff]
  exact hb'.not_ge (hmax _ hbE)

/-- The three regions of the selector are precisely the greedy sorting rule. -/
theorem exists_best (cap f : ι → K) (hc : ∀ i, 0 ≤ cap i) (hp : 0 < m)
    (hm : m ≤ ∑ i, cap i) :
    ∃ x, Best cap f m x ∧ ∃ (r θ : K), (∃ i, r = f i) ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      ∀ i, x i = if r < f i then cap i else if r = f i then θ * cap i else 0 := by
  obtain ⟨r,hr,hlo,hhi⟩ := choose_threshold cap f hp hm
  let a (i : ι) := if r < f i then cap i else 0
  let b (i : ι) := if r = f i then cap i else 0
  have sum : ∑ i, (if r ≤ f i then cap i else 0) = (∑ i, a i) + ∑ i, b i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy r (f i) with h | h | h
    · simp [a,b,h,h.le,h.ne]
    · simp [a,b,h]
    · simp [a,b,h.not_ge,h.not_gt,h.ne']
  change ∑ i, a i ≤ m at hlo
  rw [sum] at hhi
  have frac : ∃ θ : K, 0 ≤ θ ∧ θ ≤ 1 ∧ (∑ i, a i) + θ * ∑ i, b i = m := by
    rcases hlo.eq_or_lt with he | ht
    · exact ⟨0,le_rfl,zero_le_one, by rw [zero_mul,add_zero,he]⟩
    · have hpos : 0 < ∑ i, b i := by linarith
      refine ⟨(m - ∑ i, a i) / ∑ i, b i, div_nonneg (sub_nonneg.mpr hlo) hpos.le,
        (div_le_one hpos).mpr (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
  obtain ⟨θ,hθ,hθ',he⟩ := frac
  let x (i : ι) := if r < f i then cap i else if r = f i then θ * cap i else 0
  have hb (i : ι) : 0 ≤ x i ∧ x i ≤ cap i := by
    unfold x
    split_ifs
    · exact ⟨hc i,le_rfl⟩
    · exact ⟨mul_nonneg hθ (hc i),mul_le_of_le_one_left (hc i) hθ'⟩
    · exact ⟨le_rfl,hc i⟩
  have sm : ∑ i, x i = m := by
    rw [← he,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : r < f i
    · simp [a,b,x,h,h.ne]
    · simp [a,b,x,h,mul_ite]
  refine ⟨x, ⟨⟨hb,sm⟩,?_⟩, r,θ,hr,hθ,hθ',fun _ => rfl⟩
  intro z hz
  have shift (i : ι) : (f i - r) * z i ≤ (f i - r) * x i := by
    rcases lt_trichotomy r (f i) with h | h | h
    · rw [show x i = cap i from ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (hz.range i).2 (sub_nonneg.mpr h.le)
    · simp [h]
    · rw [show x i = 0 by simp [x,h.not_gt,h.ne'],mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (hz.range i).1
  have hsum := sum_le_sum (s := univ) (fun i _ => shift i)
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hz.mass,sm] at hsum
  exact (sub_le_sub_iff_right _).mp hsum

/-- Compare an arbitrary eligible unit with the best normalized upper half.
The final summand is the contribution of the entire lower side. -/
theorem unit_le_half {lo up : ι → K} (hl : ∀ i, 0 ≤ lo i) (hu : ∀ i, 0 ≤ up i)
    (hf : ∀ i, 0 ≤ f i) (hm : ∑ i, lo i ≤ 1/2)
    (hx : Selection (fun i => up i + lo i) 1 x) (hz : Best up f (1/2) z) :
    gain f x ≤ 2 * gain f z + gain f lo := by
  let u (i : ι) := min (x i) (up i)
  have u0 (i : ι) : 0 ≤ u i := le_min (hx.range i).1 (hu i)
  have ux (i : ι) : u i ≤ x i := min_le_left _ _
  have xl (i : ι) : x i ≤ u i + lo i := by
    unfold u
    rcases le_total (x i) (up i) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (hl i)
    · rw [min_eq_right h]
      exact (hx.range i).2
  have m1 : ∑ i, u i ≤ 1 := (sum_le_sum (fun i _ => ux i)).trans_eq hx.mass
  have m2 : 1/2 ≤ ∑ i, u i := by
    have h := sum_le_sum (s := univ) (fun i _ => xl i)
    rw [hx.mass,sum_add_distrib] at h
    linarith
  have mp : 0 < ∑ i, u i := lt_of_lt_of_le (by norm_num) m2
  let θ := (1/2) / (∑ i, u i)
  have θ0 : 0 ≤ θ := div_nonneg (by norm_num) mp.le
  have θ1 : θ ≤ 1 := (div_le_one mp).mpr m2
  have θ2 : 1/2 ≤ θ := (le_div_iff₀ mp).mpr (mul_le_of_le_one_right (by norm_num) m1)
  have sel : Selection up (1/2) (fun i => θ * u i) := by
    refine ⟨fun i => ⟨mul_nonneg θ0 (u0 i), (mul_le_of_le_one_left (u0 i) θ1).trans
      (min_le_right _ _)⟩, ?_⟩
    rw [← mul_sum]
    exact div_mul_cancel₀ _ mp.ne'
  have cmp := hz.optimal _ sel
  have eq : gain f (fun i => θ * u i) = θ * gain f u := by
    rw [gain,gain,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq] at cmp
  have nn : 0 ≤ gain f u := sum_nonneg fun i _ => mul_nonneg (hf i) (u0 i)
  have bound : gain f u ≤ 2 * gain f z := by
    linarith only [cmp,mul_le_mul_of_nonneg_right θ2 nn]
  refine le_trans ?_ (add_le_add_left bound (gain f lo))
  unfold gain
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (xl i) (hf i)

/-- Both applications of equation (8) use this statement. The lower masses
can be zero. There is no division by the total mass in the conclusion. -/
theorem equation_eight {lo up : ι → K} (hl : ∀ i, 0 ≤ lo i) (hu : ∀ i, 0 ≤ up i)
    (hf : ∀ i, 0 ≤ f i) (hm : ∑ i, lo i ≤ 1/2)
    (hx : Best (fun i => up i + lo i) f 1 x) (hz : Best up f (1/2) z)
    {d g : K} (law : gain f lo = d*g) :
    gain f x ≤ 2 * gain f z + d*g := by
  rw [← law]
  exact unit_le_half hl hu hf hm hx.toSelection hz

end ATSP.Scale.Ports
