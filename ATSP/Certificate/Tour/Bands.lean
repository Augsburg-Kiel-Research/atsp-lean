/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Keys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Single-name and threshold rows in rational units

At a deterministic endpoint, one common threshold gives all four band
inequalities. The proof of the join inequality retains this threshold
until the two estimates have been added.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

def rate (n : ℕ) : ℚ := n / (U:ℚ)

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n :=
  div_nonneg (Nat.cast_nonneg _) (by decide +kernel)

structure Bounds (s : Scales.Row) : Prop where
  alpha : rate s.l ≤ rate s.a
  beta : rate s.b ≤ 1
  half : rate s.e ≤ 1/2

private theorem rate_cast (n : ℕ) : (rate n:ℝ) = Scales.fraction n := by
  simp [rate,U,Scales.fraction]

private theorem valid_bounds {r : Scales.Row} {rs : List Scales.Row} {l t q : ℝ}
    (h : Scales.Valid l t q rs) (hr : r ∈ rs) : Bounds r := by
  induction rs generalizing l t q with
  | nil => simp at hr
  | cons w rs ih =>
    rw [Scales.Valid] at h
    obtain ⟨_,_,_,_,ha,_,hb,_,_,_,_,he,hs⟩ := h
    rcases List.mem_cons.mp hr with rfl|hr
    · constructor <;> rw [← Rat.cast_le (K := ℝ)] <;> simp only [rate_cast,Rat.cast_one,
        Rat.cast_div,Rat.cast_ofNat] <;> assumption
    · exact ih hs hr

theorem bounds_of_mem {s : Scales.Row} (h : s ∈ Scales.rows) : Bounds s :=
  valid_bounds Scales.rows_valid h

structure VertexRows (s : Scales.Row) (z : ℕ → ℚ) (v : Location) : Prop where
  c : v.c.eval z ≤ v.P.eval z
  d : v.d.eval z ≤ v.S.eval z
  r : v.r.eval z ≤ v.Q.eval z
  H : v.H.eval z ≤ v.f.eval z
  G : v.G.eval z ≤ v.g.eval z
  F : v.F.eval z ≤ v.P.eval z + rate s.e * v.H.eval z
  J : v.J.eval z ≤ v.Q.eval z + rate s.e * v.G.eval z
  meanF : v.P.eval z/2 + 27/100 * v.f.eval z ≤ v.F.eval z
  meanJ : v.Q.eval z/2 + 27/100 * v.g.eval z ≤ v.J.eval z

theorem VertexRows.sound {s : Scales.Row} {z : ℕ → ℚ} {v : Location} (h : VertexRows s z v)
    (k : Single) : (single s.e v k).eval z ≤ 0 := by
  obtain ⟨hc,hd,hr,hH,hG,hF,hJ,hm,hn⟩ := h
  norm_num [rate,U,Scales.unit] at hF hJ
  cases k <;> norm_num [single,U,Scales.unit]
  · linarith only [hc]
  · linarith only [hd]
  · linarith only [hr]
  · linarith only [hH]
  · linarith only [hG]
  · linarith only [hF]
  · linarith only [hJ]
  · linarith only [hm]
  · linarith only [hn]

structure AtThreshold (E A C f H r : ℚ) : Prop where
  lo : 0 ≤ r
  hi : r ≤ 1
  last : r ≤ C
  product : H = (1-r)*f
  upper : 2*A ≤ C + 2*E*H + r

structure BandRows (E A C f H lo hi : ℚ) : Prop where
  branch : lo ≤ C
  trim : H ≤ (1-lo)*f
  top : A ≤ C/2 + hi/2 + E*(1-hi)*f
  join : 2*A + (1-2*E)*H ≤ C + hi + (1-hi)*f

theorem AtThreshold.band_rows {E A C f H r lo hi : ℚ}
    (h : AtThreshold E A C f H r) (hE : E ≤ 1/2)
    (hf : 0 ≤ f ∧ f ≤ 1) (hl : lo ≤ r) (hr : r ≤ hi) : BandRows E A C f H lo hi := by
  have hc : 0 ≤ 1/2 - E*f := sub_nonneg.mpr (calc
    _ ≤ 1/2*f := mul_le_mul_of_nonneg_right hE hf.1
    _ ≤ 1/2 := mul_le_of_le_one_right (by norm_num) hf.2)
  have ht := mul_nonneg (sub_nonneg.mpr hr) hc
  have hj := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hf.2)
  have hu := h.upper
  rw [h.product] at hu
  refine ⟨hl.trans h.last,?_,?_,?_⟩
  · rw [h.product]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hl 1) hf.1
  · linarith only [hu,ht]
  · rw [h.product]
    linarith only [hu,hj]

def Inside (q : ℤ × ℤ) (r : ℚ) : Prop :=
  (q.1:ℚ)/100 ≤ r ∧ r ≤ (q.2:ℚ)/100

theorem choose_x {r : ℚ} (hl : 0 ≤ r) (hr : r ≤ 1) : ∃ i, Inside (xRange i) r := by
  rcases le_or_gt r (24/100) with he|ha
  · refine ⟨0,?_⟩
    norm_num [Inside,xRange]
    constructor <;> linarith
  rcases le_or_gt r (29/100) with he|hb
  · refine ⟨1,?_⟩
    norm_num [Inside,xRange]
    constructor <;> linarith
  rcases le_or_gt r (33/100) with he|hc
  · refine ⟨2,?_⟩
    norm_num [Inside,xRange]
    constructor <;> linarith
  rcases le_or_gt r (37/100) with he|hd
  · refine ⟨3,?_⟩
    norm_num [Inside,xRange]
    constructor <;> linarith
  refine ⟨4,?_⟩
  norm_num [Inside,xRange]
  constructor <;> linarith

theorem choose_y {r : ℚ} (hl : 0 ≤ r) (hr : r ≤ 1) : ∃ i, Inside (yRange i) r := by
  rcases le_or_gt r (16/100) with he|ha
  · refine ⟨0,?_⟩
    norm_num [Inside,yRange]
    constructor <;> linarith
  rcases le_or_gt r (21/100) with he|hb
  · refine ⟨1,?_⟩
    norm_num [Inside,yRange]
    constructor <;> linarith
  rcases le_or_gt r (25/100) with he|hc
  · refine ⟨2,?_⟩
    norm_num [Inside,yRange]
    constructor <;> linarith
  rcases le_or_gt r (29/100) with he|hd
  · refine ⟨3,?_⟩
    norm_num [Inside,yRange]
    constructor <;> linarith
  refine ⟨4,?_⟩
  norm_num [Inside,yRange]
  constructor <;> linarith

theorem BandRows.sound {E : ℕ} {a c f h : Expr} {z : ℕ → ℚ} {q : ℤ × ℤ}
    (hr : BandRows (rate E) (a.eval z) (c.eval z) (f.eval z) (h.eval z)
      ((q.1:ℚ)/100) ((q.2:ℚ)/100)) (hz : z 0 = 1) (k : Threshold) :
    (band E q a c f h k).eval z ≤ 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := hr
  norm_num [rate,U,Scales.unit] at h3 h4
  cases k <;> norm_num [band,U,Scales.unit,hz]
  · linarith only [h1]
  · linarith only [h2]
  · linarith only [h3]
  · linarith only [h4]

end ATSP.Certificate.Tour.Table
