/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Qualifying
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The common scale law applied to a successful middle walk

This is the final cost comparison in Lemmas 4 and 5. All charges are
fractional. The price inequality is in the original units of the block.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Prices Deletion Rank ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {T B S : Finset V} {x : Amount V}
    {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V} {L : ℚ} {d e : ℚ}
    {s : Scales.Row} {F : Finset ℚ}

theorem selected (D : Scale.Distribution (Scale.cuts F) Scales.rows) (he : 0 < e)
    (hhalf : e < 1/2) (cut : 1/e ∈ F) (hr : Scale.rowFor (1/e) 2 Scales.rows = some s) :
    Scale.Selected (1/(e:ℝ)) 2 Scales.rows s := by
  obtain ⟨u,hu,_⟩ := D.threshold (d := 0) (e := e) le_rfl (by exact_mod_cast he.le)
    (by exact_mod_cast he) (by simpa using (Rat.cast_lt (K := ℝ)).mpr hhalf) (Scale.mem_cuts cut)
  have heq : Scale.rowFor (1/e) 2 Scales.rows = some u :=
    Scale.rowFor_eq (by simpa using hu)
  exact (Option.some.inj (heq.symm.trans hr)) ▸ hu

theorem expectation_div (μ : Scale.Law) (f : Scale.Charge) (l : ℝ) :
    Scale.expectation μ (fun t o => f t o / l) = Scale.expectation μ f / l := by
  unfold Scale.expectation
  rw [div_eq_mul_inv (Scale.avg _ _),mul_comm,← Scale.avg_mul]
  exact Scale.avg_congr fun _ _ => by ring

/-- Two orientations are combined before rounding. The selected code
need only realize the reduction promised to the walk test. -/
theorem first_gate_bound (D : Scale.Distribution (Scale.cuts F) Scales.rows)
    (hd : 0 < d) (he : d ≤ e) (hhalf : e < 1/2) (cut : 1/e ∈ F)
    (hr : Scale.rowFor (1/e) 2 Scales.rows = some s)
    (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    (H : Candidate x T) {U : T → T → ℚ} (hl : 0 < L)
    (good : H.Good (localPrice Y S T L) U (load s d e))
    {a b R J X Z A₂ : ℝ} (hj : 0 ≤ J) (hx : X ≤ 3) (hz : 0 ≤ Z) (ha : 0 ≤ A₂)
    (red : (U H.start H.stop : ℝ) ≤ Scale.reduction s (load s d e) a b R J X Z A₂)
    (f : Scale.Charge)
    (pointwise : ∀ t, 2 ≤ t → t < 3 → f t false + f t true ≤ (L : ℝ) *
      (2*((fare (localPrice Y S T L) H.start H.trail : ℝ) + (2-a-b)) - R +
        Scale.excess d e J X Z A₂ t)) :
    Scale.expectation D.law f ≤ Scale.allowance *
      (coverage (residual Y S) H.start H.trail : ℝ) := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hl
  have avg := D.first_gate (d := d) (e := e) (by exact_mod_cast hd.le)
    (by exact_mod_cast he) (by exact_mod_cast hd.trans_le he)
    (by simpa using (Rat.cast_lt (K := ℝ)).mpr hhalf) (Scale.mem_cuts cut)
    (selected D (hd.trans_le he) hhalf cut hr) (a := a) (b := b) (R := R)
    (W := fare (localPrice Y S T L) H.start H.trail) hj hx hz ha
    (fun t o => f t o / (L:ℝ)) (by
      intro t lo hi
      rw [← add_div,div_le_iff₀ hp,mul_comm]
      exact pointwise t lo hi)
  have eq : Scale.reference Scales.rows s d e = (load s d e : ℝ) :=
    (Scale.referenceQ_cast _ _ _ _).symm
  rw [expectation_div,eq] at avg
  have walk : ((2 + load s d e + 1/100000000 - U H.start H.stop : ℚ) : ℝ) ≤
      (H.value (localPrice Y S T L) : ℝ) := Rat.cast_le.mpr good
  unfold Candidate.value score at walk
  rw [restrict_coverage ht h H.path] at walk
  unfold Certificate.Tour.B at walk
  push_cast at walk
  have cmp : Scale.expectation D.law f / L ≤
      Scale.allowance * ((coverage (residual Y S) H.start H.trail : ℝ) / L) := by
    unfold Scale.allowance Scale.eps at *
    linarith only [walk,red,avg]
  rw [← mul_div_assoc] at cmp
  exact (div_le_div_iff_of_pos_right hp).mp cmp

end ATSP.Local
