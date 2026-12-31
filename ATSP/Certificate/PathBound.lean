/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith

/-! # Final scalar implication of Appendix I.6

All parameters are rational. The two return constructions and the estimate
from Lemma 21 are explicit hypotheses, so this does not assert Theorem 3.
-/

@[expose] public section
namespace ATSP.Certificate.PathBound

def μ : ℚ := 200391259 / 100000000
def B : ℚ := 3807 / 1000
def K : ℚ := B - 1
def ρ : ℚ := 77 / 200
def C : ℚ := ((72 / 25) * (K - 1) + 24 / 125) / 2
def L : ℚ := C + 72 / 25 + (7 / 25) / B
def J : ℚ := 2 * (24 / 125) + 2 * (7 / 25) / B + ρ

/-- Eliminate the diameter sum, arm costs, and saving. No division by the
LP value is needed, including when it vanishes. The potential may be negative. -/
theorem combine {M p Z D arms saving cost : ℚ}
    (hprice : 0 ≤ M) (hpaths : 2 * p ≤ Z) (hdisjoint : Z ≤ M)
    (hmedian : (L - C) * saving ≥ C * arms - (M - p) + ρ * p - J * D)
    (htable : saving ≥ K * D - arms)
    (hscaled : cost ≤ (μ + B) * M + (μ - 2) * D - p - saving)
    (htwo : cost ≤ 6 * M - 3 * Z + D + arms - p) :
    cost ≤ (8995130 / 1000000) * (M - p) := by
  unfold L C J K B ρ μ at *
  linarith

end ATSP.Certificate.PathBound
