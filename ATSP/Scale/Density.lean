/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Law
import Mathlib.Tactic.Linarith

/-!
# Exact discretization of the density λ/s

Split at the finitely many relevant thresholds. On (a,b), the single
scale (b−a)/log(b/a) with weight λ log(b/a) realizes the exact mass and
first moment. Thus no numerical integration or limit passage is necessary.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scale
open Finset

variable {a b c L : ℝ} {μ ν : Law}

theorem prob_append (μ ν : Law) (r : ℝ) :
    prob (μ ++ ν) r = prob μ r + prob ν r := below_append _ _ _ _

theorem moment_append (μ ν : Law) (r : ℝ) :
    moment (μ ++ ν) r = moment μ r + moment ν r := below_append _ _ _ _

theorem mass_append (μ ν : Law) : mass (μ ++ ν) = mass μ + mass ν := avg_append _ _ _
theorem first_append (μ ν : Law) : first (μ ++ ν) = first μ + first ν := avg_append _ _ _

private theorem log_mean (ha : 0 < a) (hab : a < b) :
    a < (b-a) / Real.log (b/a) ∧ (b-a) / Real.log (b/a) < b := by
  have hb := ha.trans hab
  have hr : 1 < b/a := (one_lt_div ha).mpr hab
  have hs : a/b < 1 := (div_lt_one hb).mpr hab
  have hl := Real.log_pos hr
  have hu := Real.log_lt_sub_one_of_pos (div_pos hb ha) hr.ne'
  have hv := Real.log_lt_sub_one_of_pos (div_pos ha hb) hs.ne
  rw [← inv_div,Real.log_inv,inv_div] at hv
  rw [lt_div_iff₀ hl,div_lt_iff₀ hl]
  have lt1 := mul_lt_mul_of_pos_right hu ha
  have lt2 := mul_lt_mul_of_pos_right hv hb
  rw [sub_mul,div_mul_cancel₀ _ ha.ne'] at lt1
  rw [sub_mul,div_mul_cancel₀ _ hb.ne'] at lt2
  constructor <;> linarith

structure Density (T : Finset ℝ) (L a b : ℝ) (μ : Law) : Prop where
  inside : Block μ a b
  strict : ∀ p ∈ μ, a < p.1
  total : mass μ = L * Real.log (b/a)
  value : first μ = L * (b-a)
  cuts : ∀ r ∈ T, a < r → r < b →
    prob μ r = L * Real.log (r/a) ∧ moment μ r = L * (r-a)

private theorem unsplit (ha : 0 < a) (hab : a < b) (hL : 0 ≤ L) :
    ∃ μ, Density ∅ L a b μ := by
  have hp := Real.log_pos ((one_lt_div ha).mpr hab)
  let w := L * Real.log (b/a)
  let s := (b-a)/Real.log (b/a)
  obtain ⟨hl,hu⟩ := log_mean ha hab
  refine ⟨[(s,w)], Block.single hl.le hu (mul_nonneg hL hp.le), ?_, ?_, ?_, by simp⟩
  · intro p h
    obtain rfl : p = (s,w) := by simpa using h
    exact hl
  · simp [mass,w]
  · simp [first,w,s,mul_assoc,mul_div_cancel₀ _ hp.ne']

private theorem sum_logs (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (L : ℝ) :
    L * Real.log (b/a) + L * Real.log (c/b) = L * Real.log (c/a) := by
  rw [Real.log_div hb.ne' ha.ne', Real.log_div hc.ne' hb.ne', Real.log_div hc.ne' ha.ne']
  ring

private theorem join {T : Finset ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : Density T L a b μ) (k : Density T L b c ν) :
    Density (insert b T) L a c (μ ++ ν) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  refine ⟨h.inside.append k.inside hab.le hbc.le, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with he | he
    · exact h.strict _ he
    · exact hab.trans (k.strict _ he)
  · rw [mass_append,h.total,k.total,sum_logs ha hb hc]
  · rw [first_append,h.value,k.value]
    ring
  · intro r hr hr1 hr2
    rw [prob_append,moment_append]
    rcases lt_trichotomy r b with lt | rfl | gt
    · obtain ⟨hp,hm⟩ := h.cuts r ((mem_insert.mp hr).resolve_left lt.ne) hr1 lt
      have p0 : prob ν r = 0 := k.inside.before lt.le _
      have m0 : moment ν r = 0 := k.inside.before lt.le _
      simp [hp,hm,p0,m0]
    · have hp : prob μ r = mass μ := h.inside.after le_rfl _
      have hm : moment μ r = first μ := h.inside.after le_rfl _
      have p0 : prob ν r = 0 := k.inside.before le_rfl _
      have m0 : moment ν r = 0 := k.inside.before le_rfl _
      simp [hp,hm,p0,m0,h.total,h.value]
    · obtain ⟨hp,hm⟩ := k.cuts r ((mem_insert.mp hr).resolve_left gt.ne') gt hr2
      have p : prob μ r = mass μ := h.inside.after gt.le _
      have m : moment μ r = first μ := h.inside.after gt.le _
      rw [hp,hm,p,m,h.total,h.value,sum_logs ha hb (ha.trans hr1)]
      exact ⟨rfl, by ring⟩

theorem density (T : Finset ℝ) (ha : 0 < a) (hab : a < b) (hL : 0 ≤ L) :
    ∃ μ, Density T L a b μ := by
  induction T using Finset.induction_on generalizing a b with
  | empty => exact unsplit ha hab hL
  | insert r T _ ih =>
    by_cases hr : a < r ∧ r < b
    · obtain ⟨μ,h⟩ := ih ha hr.1
      obtain ⟨ν,k⟩ := ih (ha.trans hr.1) hr.2
      exact ⟨_,join ha hr.1 hr.2 h k⟩
    · obtain ⟨μ,h⟩ := ih ha hab
      refine ⟨μ,h.inside,h.strict,h.total,h.value,fun t ht ha hb => ?_⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact (hr ⟨ha,hb⟩).elim
      · exact h.cuts _ ht ha hb

theorem Density.at_cut {T : Finset ℝ} (h : Density T L a b μ) {r : ℝ}
    (hr : r ∈ T) (hl : a < r) (hu : r ≤ b) :
    prob μ r = L * Real.log (r/a) ∧ moment μ r = L * (r-a) := by
  rcases hu.eq_or_lt with rfl | lt
  · exact ⟨(h.inside.after le_rfl (fun _ => 1)).trans h.total,
      (h.inside.after le_rfl id).trans h.value⟩
  · exact h.cuts r hr hl lt

end ATSP.Scale
