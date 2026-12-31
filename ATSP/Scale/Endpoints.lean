/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Distribution
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational row selection and the simultaneous left-limit tests (Section 8)

The decision flag `true` means using the entire pattern just to the left
of the endpoint, including every tied threshold. The amounts themselves
are always evaluated at the rational endpoint. An affine upper bound on
each pattern suffices, without assumptions on continuity or slope sign.
-/

@[expose] public section
namespace ATSP.Scale

open ATSP.Certificate.Tour.Scales Finset

def ratioQ (w : Row) : ℚ := w.ratio.num / (unit : ℚ)

def stopQ : ℚ → List Row → ℚ
  | t, [] => t
  | t, w :: ws => stopQ (t * ratioQ w) ws

def rowFor (r : ℚ) : ℚ → List Row → Option Row
  | _, [] => none
  | _, [w] => some w
  | t, w :: z :: ws =>
    if r ≤ t * ratioQ w then some w else rowFor r (t * ratioQ w) (z :: ws)

def referenceQ (ws : List Row) (w : Row) (d e : ℚ) : ℚ :=
  d * (w.l / (unit : ℚ)) * min (1/e) (stopQ 2 ws)

theorem ratioQ_cast (w : Row) : (ratioQ w : ℝ) = w.ratio.value := by
  simp [ratioQ,Ratio.value]

theorem stopQ_cast (t : ℚ) (ws : List Row) : (stopQ t ws : ℝ) = stop t ws := by
  induction ws generalizing t with
  | nil => rfl
  | cons w ws ih => rw [stopQ,ih,Rat.cast_mul,ratioQ_cast,stop]

theorem referenceQ_cast (ws : List Row) (w : Row) (d e : ℚ) :
    (referenceQ ws w d e : ℝ) = reference ws w d e := by
  simp [referenceQ,reference,stopQ_cast,fraction]

theorem rowFor_eq {r t : ℚ} {ws : List Row} {w : Row} (h : Selected r t ws w) :
    rowFor r t ws = some w := by
  induction ws generalizing t with
  | nil => cases h
  | cons z zs ih =>
    cases h with
    | here _ hi =>
      cases zs with
      | nil => rfl
      | cons u us =>
        have le := hi.resolve_right (by simp)
        have hle : r ≤ t * ratioQ w := by
          rw [← Rat.cast_le (K := ℝ),Rat.cast_mul,ratioQ_cast]
          exact le
        rw [rowFor,ite_eq_left hle]
    | later gt hn =>
      have hgt : t * ratioQ z < r := by
        rw [← Rat.cast_lt (K := ℝ),Rat.cast_mul,ratioQ_cast]
        exact gt
      have hh : Selected r ((t * ratioQ z : ℚ) : ℝ) zs w := by
        rw [Rat.cast_mul,ratioQ_cast]
        exact hn
      cases zs with
      | nil => cases hn
      | cons u us => rw [rowFor,ite_eq_right hgt.not_ge,ih hh]

abbrev Test := ℚ × Bool

def interior (T : Finset ℚ) : Finset ℚ := T.filter fun r => 2 < r ∧ r ≤ 3

def tests (T : Finset ℚ) : Finset Test :=
  {(2,false),(3,false)} ∪ ((interior T).image (fun r => (r,false)) ∪
                            (interior T).image (fun r => (r,true)))

theorem tests_card (T : Finset ℚ) : (tests T).card ≤ 2 + 2*T.card := by
  have h : (interior T).card ≤ T.card := card_filter_le _ _
  have f : ((interior T).image (fun r => (r,false))).card ≤ T.card :=
    card_image_le.trans h
  have g : ((interior T).image (fun r => (r,true))).card ≤ T.card :=
    card_image_le.trans h
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (by decide)
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add f g

theorem mem_tests {p : Test} {T : Finset ℚ} (h : p ∈ tests T) :
    2 ≤ p.1 ∧ p.1 ≤ 3 ∧ (p.2 = true → 2 < p.1 ∧ p.1 ∈ T) := by
  rw [tests, mem_union, mem_insert,mem_singleton,mem_union] at h
  rcases h with (rfl | rfl) | h | h
  · norm_num
  · norm_num
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hr
    exact ⟨hl.le,hu,by simp⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    obtain ⟨ht,hl,hu⟩ := mem_filter.mp hr
    exact ⟨hl.le,hu,fun _ => ⟨hl,ht⟩⟩

/-- All thresholds and orientations use this one common flag. -/
def patternQ (T : Finset ℚ) (p : Test) : Finset ℚ :=
  T.filter fun r => p.1 < r ∨ (p.2 = true ∧ p.1 = r)

noncomputable def pattern (T : Finset ℚ) (s : ℝ) : Finset ℚ :=
  T.filter fun r => s < (r : ℝ)

theorem pattern_at (T : Finset ℚ) (s : ℚ) :
    patternQ T (s,false) = pattern T s := by
  ext
  simp [patternQ,pattern]

theorem low_rule {T : Finset ℚ} {e : ℚ} (he : 0 < e) (h : 1/e ∈ T) (p : Test) :
    1/e ∈ patternQ T p ↔ p.1*e < 1 ∨ (p.2 = true ∧ p.1*e = 1) := by
  simp only [patternQ,mem_filter,h,true_and,lt_div_iff₀ he,eq_div_iff he.ne']

/-- The extra low choice at equality obeys both capacity bounds. -/
theorem low_feasible {T : Finset ℚ} {p : Test} (hp : p ∈ tests T) {d e : ℚ}
    (hd : 0 ≤ d) (hde : d ≤ e) (he : 0 < e) (hl : 1/e ∈ patternQ T p) :
    0 < 1/p.1 ∧ 1/p.1 ≤ 1/2 ∧ d ≤ e ∧ e ≤ 1/p.1 ∧
      1/p.1 ≤ 1-d ∧ 0 ≤ p.1*d ∧ p.1*d ≤ 1 := by
  have hs := (mem_tests hp).1
  have hpos : 0 < p.1 := by linarith
  have hu := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hs
  have hh := (low_rule he (mem_filter.mp hl).1 p).mp hl
  have hu' : p.1*e ≤ 1 := hh.elim le_of_lt (fun t => t.2.le)
  have hc : e ≤ 1/p.1 := (le_div_iff₀ hpos).mpr (by rw [mul_comm];exact hu')
  exact ⟨one_div_pos.mpr hpos,hu,hde,hc,by linarith,mul_nonneg hpos.le hd,
    (mul_le_mul_of_nonneg_left hde hpos.le).trans hu'⟩

/-- The lower endpoint takes its ordinary pattern, the upper endpoint takes
the left pattern when it is itself a threshold. -/
theorem bracket (T : Finset ℚ) (s : ℝ) (lo : 2 ≤ s) (hi : s < 3) :
    ∃ p ∈ tests T, ∃ q ∈ tests T, (p.1 : ℝ) ≤ s ∧ s ≤ (q.1 : ℝ) ∧
      patternQ T p = pattern T s ∧ patternQ T q = pattern T s := by
  let L := (insert 2 (interior T)).filter fun r : ℚ => (r : ℝ) ≤ s
  let H := (insert 3 (interior T)).filter fun r : ℚ => s < (r : ℝ)
  have l2 : (2 : ℚ) ∈ L := mem_filter.mpr ⟨mem_insert_self _ _,by simpa using lo⟩
  have h3 : (3 : ℚ) ∈ H := mem_filter.mpr ⟨mem_insert_self _ _,by simpa using hi⟩
  obtain ⟨a,ha,ma⟩ := exists_max_image L (fun r : ℚ => (r : ℝ)) ⟨2,l2⟩
  obtain ⟨b,hb,mb⟩ := exists_min_image H (fun r : ℚ => (r : ℝ)) ⟨3,h3⟩
  obtain ⟨ha',has⟩ := mem_filter.mp ha
  obtain ⟨hb',hsb⟩ := mem_filter.mp hb
  have ha2 : 2 ≤ (a : ℝ) := by simpa using ma 2 l2
  have hb3 : (b : ℝ) ≤ 3 := by simpa using mb 3 h3
  have hx (r : ℚ) (hr : r ∈ T) (hl : 2 < (r : ℝ)) (hu : (r : ℝ) ≤ 3) :
      r ∈ interior T := mem_filter.mpr ⟨hr,by exact_mod_cast hl,by exact_mod_cast hu⟩
  refine ⟨(a,false),?_, (b,decide (b ∈ T)),?_,has,hsb.le,?_,?_⟩
  · rcases mem_insert.mp ha' with rfl | hm
    · exact mem_union_left _ (mem_insert_self _ _)
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,hm,rfl⟩))
  · by_cases hm : b ∈ T
    · have hbi := hx b hm (lo.trans_lt hsb) hb3
      rw [decide_eq_true hm]
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hbi,rfl⟩))
    · have e : b = 3 := (mem_insert.mp hb').resolve_right fun he => hm (mem_filter.mp he).1
      rw [decide_eq_false hm,e]
      exact mem_union_left _ (mem_insert.mpr (.inr (mem_singleton_self _)))
  · rw [pattern_at]
    ext r
    simp only [pattern,mem_filter]
    refine and_congr_right fun hr => ⟨fun h => ?_,fun h => has.trans_lt h⟩
    by_contra hn
    have hrs := le_of_not_gt hn
    exact h.not_ge (ma r (mem_filter.mpr ⟨mem_insert_of_mem
      (hx r hr (ha2.trans_lt h) (hrs.trans hi.le)),hrs⟩))
  · ext r
    simp only [patternQ,pattern,mem_filter,decide_eq_true_eq]
    refine and_congr_right fun hr => ⟨?_,fun h => ?_⟩
    · rintro (hlt | ⟨_,rfl⟩)
      · exact hsb.trans (by exact_mod_cast hlt : (b : ℝ) < r)
      · exact hsb
    · rcases lt_trichotomy b r with hlt | rfl | hgt
      · exact .inl hlt
      · exact .inr ⟨hr,rfl⟩
      · have hh : (r : ℝ) < b := by exact_mod_cast hgt
        exact (hh.not_ge (mb r (mem_filter.mpr ⟨mem_insert_of_mem
          (hx r hr (lo.trans_lt h) (hh.le.trans hb3)),h⟩))).elim

/-- The affine coefficients may depend on the complete pattern and the
orientation. In particular, descendants can deactivate at a threshold. -/
abbrev Lines := Finset ℚ → Bool → ℝ × ℝ

noncomputable def linear (f : Lines) (S : Finset ℚ) (o : Bool) (s : ℝ) : ℝ :=
  (f S o).1 + s * (f S o).2

noncomputable def trial (f : Lines) (T : Finset ℚ) (p : Test) (o : Bool) :=
  linear f (patternQ T p) o p.1

noncomputable def value (f : Lines) (T : Finset ℚ) (s : ℝ) (o : Bool) :=
  linear f (pattern T s) o s

theorem endpoint (T : Finset ℚ) (f : Lines) (s : ℝ) (o : Bool) (lo : 2 ≤ s) (hi : s < 3) :
    ∃ p ∈ tests T, trial f T p o ≤ value f T s o := by
  obtain ⟨p,hp,q,hq,hl,hu,hp',hq'⟩ := bracket T s lo hi
  rcases le_total 0 (f (pattern T s) o).2 with h | h
  · refine ⟨p,hp,?_⟩
    rw [trial,value,hp',linear,linear]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hl h) _
  · refine ⟨q,hq,?_⟩
    rw [trial,value,hq',linear,linear]
    exact add_le_add_right (mul_le_mul_of_nonpos_right hu h) _


/-- Lift the rational table of thresholds for the analysis only. -/
noncomputable def cuts (T : Finset ℚ) : Finset ℝ := T.image (fun r : ℚ => (r : ℝ))

theorem mem_cuts {T : Finset ℚ} {e : ℚ} (ht : 1/e ∈ T) :
    1/(e : ℝ) ∈ cuts T := mem_image.mpr ⟨_,ht,by simp⟩

/-- The selected row and untrimmed load are computable using only rational
operations. The probabilities themselves never enter the endpoint search. -/
theorem Distribution.rational_row {ws : List Row} {T : Finset ℚ}
    (D : Distribution (ATSP.Scale.cuts T) ws) {d e : ℚ} (hd : 0 ≤ d) (hde : d ≤ e)
    (he : 0 < e) (hhalf : e < 1/2) (ht : 1/e ∈ T) :
    ∃ w, rowFor (1/e) 2 ws = some w ∧ w ∈ ws ∧
      fraction w.l ≤ fraction w.a ∧
      fraction w.a ≤ lowProb D.law e ∧ lowProb D.law e ≤ fraction w.b ∧
      (e : ℝ) ≤ fraction w.e ∧ fraction w.e ≤ 1/2 ∧
      (referenceQ ws w d e : ℝ) - eps ≤ lowLoad D.law d e ∧
      lowLoad D.law d e ≤ (referenceQ ws w d e : ℝ) ∧
      (referenceQ ws w d e : ℝ) ≤ fraction w.l := by
  obtain ⟨w,hs,h⟩ := D.threshold (d := d) (e := e) (by exact_mod_cast hd) (by exact_mod_cast hde)
    (by exact_mod_cast he) (by simpa using (Rat.cast_lt (K := ℝ)).mpr hhalf) (mem_cuts ht)
  refine ⟨w,rowFor_eq ?_,hs.mem,?_⟩
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hs
  · rw [referenceQ_cast]
    exact h

end ATSP.Scale
