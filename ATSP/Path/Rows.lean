/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Samples
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The row contribution of three independent alternatives (Lemma 19) -/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V F : Type*} [Fintype F] {w : V → ℚ} {z : V → V → ℚ}

structure Rows (w : V → ℚ) (z : V → V → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ z i j
  le : ∀ i j, z i j ≤ w i

namespace Rows

def share (w : V → ℚ) (z : V → V → ℚ) (i j : V) := 1 - z i j / w i

def row (w : V → ℚ) (z : V → V → ℚ) (i j k l : V) :=
  w i * (share w z i j * share w z i k * share w z i l)

variable (h : Rows w z)

include h

theorem positive (i : V) : 0 ≤ w i := (h.nonneg i i).trans (h.le i i)

theorem identity (i j : V) : w i * share w z i j = w i - z i j := by
  rcases (h.positive i).eq_or_lt with hz|hp
  · have he := le_antisymm ((h.le i j).trans hz.ge) (h.nonneg i j)
    simp [← hz,he]
  · rw [share,mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']

theorem share_nonneg (i j : V) : 0 ≤ share w z i j := by
  rcases (h.positive i).eq_or_lt with hz|hp
  · simp [share,← hz]
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by rw [one_mul]; exact h.le _ _))

theorem share_le (i j : V) : share w z i j ≤ 1 :=
  sub_le_self _ (div_nonneg (h.nonneg i j) (h.positive i))

theorem row_le (i j k l : V) :
    row w z i j k l ≤ w i - z i j ∧
    row w z i j k l ≤ w i - z i k ∧
    row w z i j k l ≤ w i - z i l := by
  rw [row,← h.identity i j,← h.identity i k,← h.identity i l]
  have h₁ := mul_le_of_le_one_right (h.share_nonneg i j) (h.share_le i k)
  have h₂ := mul_le_of_le_one_left (h.share_nonneg i k) (h.share_le i j)
  have h₃ := mul_le_of_le_one_right
    (mul_nonneg (h.share_nonneg i j) (h.share_nonneg i k)) (h.share_le i l)
  have h₄ := mul_le_of_le_one_left (h.share_nonneg i l) (h₁.trans (h.share_le i j))
  exact ⟨mul_le_mul_of_nonneg_left (h₃.trans h₁) (h.positive i),
    mul_le_mul_of_nonneg_left (h₃.trans h₂) (h.positive i),
    mul_le_mul_of_nonneg_left h₄ (h.positive i)⟩

/-- Rational tangent at a remaining share of four fifths. -/
theorem row_mean (Q : Ports V F) (i : V) :
    (72 / 25 - 24 / 125) * w i - 2 * (72 / 25) * Q.mean (z i) ≤
      3 * Q.triple (row w z i) := by
  let p := Q.mean (share w z i)
  have hp : 0 ≤ p := Q.le_mean (h.share_nonneg i)
  have he : w i * p = w i - Q.mean (z i) := by
    unfold p
    rw [← Ports.mul]
    simp only [h.identity,Ports.sub,Ports.const]
  have hpoly := mul_nonneg (sq_nonneg (p - 4 / 5)) (show 0 ≤ p + 8 / 5 by linarith)
  have hv : Q.triple (row w z i) = w i * p ^ 3 := by
    unfold row p
    rw [Ports.triple_mul,Ports.triple_product]
  rw [hv]
  linarith [mul_nonneg (h.positive i) hpoly]

theorem total (Q : Ports V F) :
    (72 / 25 - 24 / 125) * Q.mean w - 2 * (72 / 25) * Q.mean (fun i => Q.mean (z i)) ≤
      3 * Q.triple (fun i j k => Q.mean (row w z i j k)) := by
  have he := Q.mono (h.row_mean Q)
  rw [Ports.sub,Ports.mul,Ports.mul,Ports.mul] at he
  exact he

end Rows
end ATSP.Path
