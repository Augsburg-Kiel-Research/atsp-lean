/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # Exact scalar bounds for the path estimates

These implications separate the finite arithmetic of Propositions 4–6 from
the construction and rounding of the network. The sign of the terminal
potential difference is unrestricted.
-/

@[expose] public section
namespace ATSP.Path

variable {M p Z D S C : ℚ}

/-- The two alternatives at scale two in Appendix G. -/
theorem first_estimate (h₁ : C ≤ 6 * M - D - p) (h₂ : C ≤ 6 * M + 3 * D - 3 * Z - p)
    (hl : 2 * p ≤ Z) (hu : Z ≤ M) :
    C ≤ 19 / 2 * (M - p) := by
  linarith

/-- Equation (31) inserted into (32) at scale two. -/
theorem scale_two_estimate (h : C ≤ 6 * M - S - p)
    (hs : 2 * max (3 * D) (3 * Z - D) - 2 * (M - p) ≤ 4 * S)
    (hl : 2 * p ≤ Z) (hu : Z ≤ M) :
    C ≤ 37 / 4 * (M - p) := by
  linarith [le_max_left (3 * D) (3 * Z - D),le_max_right (3 * D) (3 * Z - D)]

/-- The factor in Proposition 6, checked as an exact rational. -/
theorem equal_port_estimate
    (h : C ≤ (2.00391259 + 3.807) * M - S + (2.00391259 - 2) * D - p)
    (hs : 1.807 * max (2.807 * D) (2.807 * Z - D) - 2 * (M - p) ≤ 3.807 * S)
    (hl : 2 * p ≤ Z) (hu : Z ≤ M) (hn : 0 ≤ M - p) :
    C ≤ 3329169327603991 / 362331225000000 * (M - p) ∧
    C ≤ 9.188194 * (M - p) := by
  have he : C ≤ 3329169327603991 / 362331225000000 * (M - p) := by
    linarith [le_max_left (2.807 * D) (2.807 * Z - D),le_max_right (2.807 * D) (2.807 * Z - D)]
  exact ⟨he,by linarith⟩

end ATSP.Path
