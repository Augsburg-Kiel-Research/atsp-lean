/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Affine costs of ordinary walks and the small-load case -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

variable {Q : Finset ℚ} {W L d e A : ℚ} {σ : ℝ} {active : Bool}

/-- The exact rational upper bound for an ordinary node at a fixed
pattern. Only active low nodes have nonzero slope. -/
def usual (W L d e : ℚ) (P : Finset ℚ) (active : Bool) : ℚ × ℚ :=
  (W + 2*L, if active ∧ lowAt e P then 2*d*L else 0)

noncomputable def fee (W L d e : ℚ) (Q : Finset ℚ) (σ : ℝ) (active : Bool) : ℝ :=
  let v := usual W L d e (Scale.pattern Q σ) active
  (v.1 : ℝ) + σ*v.2

theorem fee_eq (hd : 0 ≤ d) (he : d ≤ e) (h : 1/e ∈ Q) :
    fee W L d e Q σ active = W + 2*(L:ℝ) +
      (if active ∧ σ*(e:ℝ) < 1 then 2*(σ*d)*L else 0) := by
  simp only [fee,usual,lowAt_iff (hd.trans he) h]
  split <;> push_cast <;> ring

theorem fee_base (hd : 0 ≤ d) (he : d ≤ e) (h : 1/e ∈ Q) (hs : 2 ≤ σ)
    (stop : active = false ∨ 1/2 ≤ e ∨ d = 0 ∨ L = 0) :
    fee W L d e Q σ active = W + 2*(L:ℝ) := by
  rw [fee_eq hd he h]
  split
  next ha =>
    rcases stop with hh|hh|hh|hh
    · simp [hh] at ha
    · have hp : (0:ℝ) ≤ e := by exact_mod_cast hd.trans he
      have hh' : (1:ℝ)/2 ≤ e := by simpa using (Rat.cast_le (K := ℝ)).mpr hh
      linarith only [mul_le_mul_of_nonneg_right hs hp,hh',ha.2]
    · simp [hh]
    · simp [hh]
  next => rw [add_zero]

theorem fee_cap (hl : 0 ≤ L) (hd : 0 ≤ d) (he : d ≤ e) (h : 1/e ∈ Q) (hs : 2 ≤ σ) :
    fee W L d e Q σ active ≤ W + 4*(L:ℝ) := by
  have hn : (0:ℝ) ≤ L := by exact_mod_cast hl
  rw [fee_eq hd he h]
  split
  next ha =>
    have bound := (mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ e by exact_mod_cast he)
      (by linarith : 0 ≤ σ)).trans ha.2.le
    linarith only [mul_le_mul_of_nonneg_right bound hn]
  next => linarith

theorem small_mean (D : Scale.Distribution (Scale.cuts Q) Scales.rows)
    (hl : 0 < L) (ha : L ≤ A) (hw : W ≤ A)
    (hd : 0 < d) (he : d ≤ e) (hhalf : e < 1/2) (cut : 1/e ∈ Q)
    (small : ∀ s, Scale.rowFor (1/e) 2 Scales.rows = some s →
      load s d e ≤ 117/200 + 1/100000000)
    (f : Scale.Charge)
    (cost : ∀ σ, 2 ≤ σ → σ < 3 → f σ false + f σ true =
      fee W L d e Q σ true + (W + 2*(L:ℝ))) :
    Scale.expectation D.law f ≤ (Scale.allowance + Scale.eps) * A := by
  obtain ⟨s,hr,_⟩ := D.rational_row hd.le he (hd.trans_le he) hhalf cut
  have hs := (Rat.cast_le (K := ℝ)).mpr (small s hr)
  unfold load at hs
  rw [Scale.referenceQ_cast] at hs
  push_cast at hs
  have ref : Scale.reference Scales.rows s d e ≤ Scale.eta + Scale.eps := by
    unfold Scale.eta Scale.allowance Scale.eps
    linarith only [hs]
  have pos : 0 < (L:ℝ) := by exact_mod_cast hl
  have le : (L:ℝ) ≤ A := by exact_mod_cast ha
  have wa : (W:ℝ) ≤ A := by exact_mod_cast hw
  have total := D.ordinary_first (d := d) (e := e) (by exact_mod_cast hd.le)
    (by exact_mod_cast he) (by exact_mod_cast hd.trans_le he)
    (by simpa using (Rat.cast_lt (K := ℝ)).mpr hhalf) (Scale.mem_cuts cut)
    (selected D (hd.trans_le he) hhalf cut hr) ref ((one_le_div pos).mpr le)
    (fun σ o => f σ o / (L:ℝ)) (by
      intro σ lo hi
      rw [← add_div,cost σ lo hi,fee_eq hd.le he cut,div_le_iff₀ pos,add_mul,← mul_div_assoc,
        div_mul_cancel₀ _ pos.ne']
      simp only [true_and]
      split <;> linarith only [wa,le])
  rw [expectation_div,← mul_div_assoc] at total
  exact (div_le_div_iff_of_pos_right pos).mp total

end ATSP.Local
