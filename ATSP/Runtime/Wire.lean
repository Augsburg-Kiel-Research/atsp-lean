/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Rendering
import Mathlib.Tactic.Linarith

/-! # Bounding each individual wire in a rounded ledger -/

set_option synthInstance.maxSize 1024
@[expose] public section
noncomputable section
namespace ATSP.Runtime
open Scaled Network Network.Portions

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} {m k : ℕ}

variable (D : Ledger x T σ τ)

theorem packet_bound (a : D.Label) :
    portion D.positions x a ≤ x a.1 := by
  have hn := D.feasible.nonneg a.1
  unfold portion delta
  split
  · next h => exact max_le hn ((sub_le_self _ (prev_nn _ _)).trans h)
  · exact hn

theorem wire_bound (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ)) (e : D.E) :
    D.gates.amount e ≤ ((k*m:ℕ) : ℚ) := by
  rw [Nat.cast_mul]
  exact mul_le_mul hs ((packet_bound D e.1).trans (hx _))
    (portion_nn _ _ _) (Nat.cast_nonneg _)

theorem wire_length (e : D.E) : (D.leg e).length ≤ 1 := by
  unfold Ledger.leg Network.Stages.Line.leg
  split <;> simp

theorem program_bound (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (c : V → V → ℚ) (a : Fin n → Tariff V) (e : D.E ⊕ Key V n) :
    (D.program c a).high e ≤ ((k*m+1:ℕ) : ℤ) := by
  cases e with
  | inl e =>
    change ⌈D.gates.amount e⌉ ≤ _
    rw [Int.ceil_le,Int.cast_natCast]
    exact (wire_bound D hx hs e).trans (by simp)
  | inr g =>
    change (1:ℤ) ≤ _
    exact_mod_cast (show 1 ≤ k * m + 1 from Nat.succ_pos _)

theorem multiplicity_bound (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    {c : V → V → ℚ} {a : Fin n → Tariff V} {z : D.E ⊕ Key V n → ℚ}
    (hz : (D.program c a).Rounding z) (e) : z e ≤ ((k*m+1:ℕ) : ℚ) := by
  apply (hz.range e).2.trans
  exact_mod_cast program_bound D hx hs c a e

end ATSP.Runtime
