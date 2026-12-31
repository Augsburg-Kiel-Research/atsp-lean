/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Names
import Mathlib.Tactic.Linarith

/-!
# From pointwise inequalities to infeasibility

The reduction uses the deterministic endpoints for the two threshold
cases and averages all other names. It assumes the pointwise graph
inequalities. No averaged inequality is required as an input.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports

/-- All checked pivot rows hold at this realized vertex. -/
def PivotValid (a : Arms) : Prop := ∀ w : CheckedPivot, w.row.affine a ≤ 0

theorem pivot_valid_of_prices {R : Type*} [Fintype R]
    {a : Arms} {y p q : R → ℚ} {i j : R → ℤ}
    (h : Hypotheses y p q i j a) : PivotValid a :=
  fun w => Pivot.eliminate w.verified h

private theorem lambda_lt_aux {s : Scales.Row} {rs : List Scales.Row} {l t q : ℝ}
    (h : Scales.Valid l t q rs) (hs : s ∈ rs) : rate s.l < 1 := by
  induction rs generalizing l t q with
  | nil => simp at hs
  | cons w rs ih =>
    rw [Scales.Valid] at h
    obtain ⟨_,_,hl,_,_,_,_,_,_,_,_,_,hr⟩ := h
    rcases List.mem_cons.mp hs with rfl|hs
    · rw [← Rat.cast_lt (K := ℝ)]
      simpa [rate,U,Scales.fraction] using hl
    · exact ih hr hs

theorem lambda_lt_one {s : Scales.Row} (h : s ∈ Scales.rows) : rate s.l < 1 :=
  lambda_lt_aux Scales.rows_valid h

namespace Names

variable {Ω V : Type*} [Fintype Ω]

structure Failure (N : Names Ω V) (s : Scales.Row) (ξ p : ℚ) : Prop where
  positive : offset < p
  level : p ≤ rate s.l
  range : 0 ≤ ξ ∧ ξ ≤ p-offset
  vertices : ∀ v, (N.value v).Box
  localRows : ∀ v, Profile.Laws s (N.value v)
  fixedY : (N.value N.y₀).P ≤ (N.value N.y₀).c
  fixedX : (N.value N.x₀).Q ≤ (N.value N.x₀).r
  thresholdX : ∃ r, AtThreshold (rate s.e) (N.value N.x₀).J (N.value N.x₀).Q
    (N.value N.x₀).g (N.value N.x₀).G r
  thresholdY : ∃ r, AtThreshold (rate s.e) (N.value N.y₀).F (N.value N.y₀).P
    (N.value N.y₀).f (N.value N.y₀).H r
  distances : N.Distances
  inequalities : N.Pointwise s ξ p
  pivots : ∀ v rev, PivotValid ((N.value v).arms s ξ rev)

variable {N : Names Ω V} {s : Scales.Row} {ξ p : ℚ}

theorem Failure.constraints (h : N.Failure s ξ p) (hs : s ∈ Scales.rows) :
    Constraints s (N.point ξ (rate s.l-p)) p := by
  have hx := h.inequalities.start_eq
  have hy := h.inequalities.stop_eq
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,h.distances.identity _ _,
    h.inequalities.pairs h.distances h.positive h.level,?_⟩
  · have hl := lambda_lt_one hs
    have hu : ξ ≤ 1 := by linarith only [h.range.2,h.level,offset_pos,hl]
    have hd : rate s.l-p ≤ 1 := by linarith only [h.positive,offset_pos,hl]
    exact assign_box ⟨h.range.1,hu⟩ ⟨sub_nonneg.mpr h.level,hd⟩ fun i =>
      Profile.mean_box N.law (fun _ => h.vertices _)
  · intro v
    apply laws_to_rows
    rw [point_profile]
    exact Profile.laws_mean N.law (fun _ => h.localRows _)
  · change (profile (N.point ξ (rate s.l-p)) y).P ≤ (profile (N.point ξ (rate s.l-p)) y).c
    rw [point_profile,hy]
    exact h.fixedY
  · change (profile (N.point ξ (rate s.l-p)) x).Q ≤ (profile (N.point ξ (rate s.l-p)) x).r
    rw [point_profile,hx]
    exact h.fixedX
  · let v := profile (N.point ξ (rate s.l-p)) x
    change ∃ r, AtThreshold (rate s.e) v.J v.Q v.g v.G r
    dsimp only [v]
    rw [point_profile,hx]
    exact h.thresholdX
  · let v := profile (N.point ξ (rate s.l-p)) y
    change ∃ r, AtThreshold (rate s.e) v.F v.P v.f v.H r
    dsimp only [v]
    rw [point_profile,hy]
    exact h.thresholdY
  · intro v rev w
    rw [← arms_to_pivot,point_profile]
    change w.row.affine ((Profile.mean N.μ (N.realized v)).arms s ξ rev) ≤ 0
    rw [Profile.arms_mean N.law,← affine_avg N.law]
    exact avg_le N.law fun _ => h.pivots _ rev w

/-- No simultaneous pointwise failure on a checked scale. -/
theorem no_failure (ex : Excluded s) (hs : s ∈ Scales.rows) :
    ¬N.Failure s ξ p := fun h => ex.reject hs (h.constraints hs)

end Names
end ATSP.Certificate.Tour.Table
