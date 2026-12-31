/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact range of the cycle-cover term -/

@[expose] public section
namespace ATSP.Cover

/-- The logarithmic term is the full coefficient through 63 vertices. -/
theorem through_63 {n : ℕ} (h : 2 ≤ n) (hn : n < 64) :
    coefficient n = (Nat.log 2 n : ℚ) := by
  rcases lt_or_ge n 14 with hs | hs
  · exact small h hs
  have lg : Nat.log 2 n ≤ 5 :=
    (Nat.log_mono_right (show n ≤ 63 by omega)).trans (by decide)
  have he : (Nat.log 2 n : ℚ) ≤ 5 := by exact_mod_cast lg
  have lo : (14 : ℚ) ≤ n := by exact_mod_cast hs
  unfold coefficient improved
  apply min_eq_left
  refine he.trans ?_
  rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < (n : ℚ))]
  linarith

theorem from_64 {n : ℕ} (hn : 64 ≤ n) : coefficient n = improved n := by
  have lg : 6 ≤ Nat.log 2 n := (show 6 ≤ Nat.log 2 64 by decide).trans (Nat.log_mono_right hn)
  have he : 6 ≤ (Nat.log 2 n : ℚ) := by exact_mod_cast lg
  apply min_eq_right
  unfold improved
  exact (sub_le_self _ (div_nonneg (by norm_num) (Nat.cast_nonneg _))).trans (by linarith)

theorem through_63_tour {V : Type*} [Fintype V] [DecidableEq V]
    (c : DirectedMetric V) (r : V) (h : 2 ≤ Fintype.card V) (hn : Fintype.card V < 64) :
    ∃ xs, Guarantee c r xs (coefficient (Fintype.card V)) := by
  rw [through_63 h hn]
  exact logarithmic c r

end ATSP.Cover
