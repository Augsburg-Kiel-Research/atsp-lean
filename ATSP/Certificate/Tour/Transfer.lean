/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Bridge
public import ATSP.Certificate.Tour.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From rational constraints to the integer affine certificate

The constraints in this file are in natural units, before band selection
and before replacing the true moment. They can be used after averaging
over the named vertices.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

variable {s : Scales.Row} {z : ℕ → ℚ} {p : ℚ}

set_option maxHeartbeats 1100000 in
theorem pair_formula (hl : 0 < rate s.l) (hz : z 0 = 1) (ij : Pair) (r : ArmChoice) (k : Code) :
    (pair s ij r k).eval z =
      2*(U:ℚ)*s.l*adjusted s z ij.arguments.1 ij.arguments.2.1 ij.arguments.2.2 r k := by
  have hn : (s.l:ℚ) ≠ 0 := by
    intro he
    simp [rate,he] at hl
  simp only [pair]
  generalize ij.arguments = triple
  rcases triple with ⟨i,j,d⟩
  cases d <;>
    norm_num [adjusted,charge,score,saving,hz,rate,K,U,Scales.unit,omega,offset,B] <;>
    field_simp <;> ring

theorem PairRows.sound (h : PairRows s z p) (hb : Bounds s) (h0 : z 0 = 1)
    (hz : ∀ n, 0 ≤ z n ∧ z n ≤ 1) (ij : Pair) (r : ArmChoice) (k : Code) :
    (pair s ij r k).eval z ≤ 0 := by
  rw [pair_formula h.lambda_pos h0]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by decide +kernel) (Nat.cast_nonneg _)) (h.adjust hb hz ij r k)

/-- All inputs are simultaneous. The inequalities for each pivot are
those after the independent elimination of the price coefficients. -/
structure Constraints (s : Scales.Row) (z : ℕ → ℚ) (p : ℚ) : Prop where
  unit : z 0 = 1
  box : ∀ j, 0 ≤ z j ∧ z j ≤ 1
  vertex : ∀ v, VertexRows s z v
  fixZ : y.P.eval z ≤ y.c.eval z
  fixW : x.Q.eval z ≤ x.r.eval z
  xThreshold : ∃ r, AtThreshold (rate s.e) (x.J.eval z) (x.Q.eval z)
    (x.g.eval z) (x.G.eval z) r
  yThreshold : ∃ r, AtThreshold (rate s.e) (y.F.eval z) (y.P.eval z)
    (y.f.eval z) (y.H.eval z) r
  distance : ∀ i j : Port, (j.atVertex.into i).eval z = (i.atVertex.outOf j).eval z
  pairs : PairRows s z p
  pivots : ∀ v rev (w : CheckedPivot), w.row.affine (pivotInput ⟨s,0,0⟩ z v rev) ≤ 0

private theorem scale_single (s : Scales.Row) :
    (0:ℚ) ≤ ((2*M*1000000000*(s.l:ℤ):ℤ):ℚ) := by
  rw [Int.cast_mul,Int.cast_natCast]
  exact mul_nonneg (by decide +kernel) (Nat.cast_nonneg _)

private theorem scale_full (s : Scales.Row) : (0:ℚ) ≤ denominator s := by
  rw [denominator,Int.cast_mul,Int.cast_natCast]
  exact mul_nonneg (by decide +kernel) (Nat.cast_nonneg _)

theorem Constraints.feasible (h : Constraints s z p) (hb : Bounds s) :
    ∃ xb yb, Feasible ⟨s,xb,yb⟩ z := by
  obtain ⟨rx,hx⟩ := h.xThreshold
  obtain ⟨ry,hy⟩ := h.yThreshold
  obtain ⟨xb,lx,hxr⟩ := choose_x hx.lo hx.hi
  obtain ⟨yb,ly,hyr⟩ := choose_y hy.lo hy.hi
  refine ⟨xb,yb,h.unit,h.box,?_⟩
  intro key
  cases key with
  | single v k =>
    rw [expression,Expr.eval_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (scale_single _) ((h.vertex v).sound k)
  | fixZ =>
    rw [expression,Expr.eval_mul,Expr.eval_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (scale_full _) (sub_nonpos.mpr h.fixZ)
  | fixW =>
    rw [expression,Expr.eval_mul,Expr.eval_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (scale_full _) (sub_nonpos.mpr h.fixW)
  | xBand k =>
    rw [expression,Expr.eval_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (scale_single _)
    exact BandRows.sound (hx.band_rows hb.half (h.box _) lx hxr) h.unit k
  | yBand k =>
    rw [expression,Expr.eval_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (scale_single _)
    exact BandRows.sound (hy.band_rows hb.half (h.box _) ly hyr) h.unit k
  | distance i j pos =>
    cases pos <;> simp [expression,h.distance]
  | pair ij r k =>
    rw [expression,Expr.eval_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by decide +kernel)
      (h.pairs.sound hb h.unit h.box ij r k)
  | pivot v rev w =>
    rw [pivot_correct _ _ _ _ h.unit]
    exact mul_nonpos_of_nonneg_of_nonpos (scale_full _) (h.pivots v rev w)

/-- The only numerical premise left is the checked row exclusion. -/
theorem Excluded.reject (h : Excluded s) (hs : s ∈ Scales.rows) (hc : Constraints s z p) :
    False := by
  obtain ⟨xb,yb,hf⟩ := hc.feasible (bounds_of_mem hs)
  exact h xb yb ⟨z,hf⟩

end ATSP.Certificate.Tour.Table
