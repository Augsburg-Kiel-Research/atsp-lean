/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Endpoint
public import ATSP.Scaled.Policy
import Mathlib.Tactic.Linarith

/-! # The common endpoint pattern, including a simultaneous left limit -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {F : Control f S} {i : Fin n} {P : Finset ℚ} {σ τ : ℚ}

def low (F : Control f S) (P : Finset ℚ) (i : Fin n) : Prop := lowAt (F.e i) P

structure ValidPattern (F : Control f S) (P : Finset ℚ) (σ τ : ℚ) : Prop where
  pos : 0 < σ
  unit : σ * τ = 1
  tau : 0 < τ
  half : τ ≤ 1/2
  active : ∀ i, low F P i → F.e i ≤ τ ∧ F.e i < 1/2
  inactive : ∀ i, ¬low F P i → τ ≤ F.e i

theorem valid_pattern {q : Scale.Test} (hq : q ∈ Scale.tests (thresholds F)) :
    ValidPattern F (Scale.patternQ (thresholds F) q) q.1 (1/q.1) := by
  obtain ⟨le,_,left⟩ := Scale.mem_tests hq
  have pos : 0 < q.1 := by linarith
  refine ⟨pos,by field_simp,one_div_pos.mpr pos,one_div_le_one_div_of_le (by norm_num) le,?_,?_⟩
  · intro j low
    rcases low with hz|hh
    · rw [hz]
      exact ⟨(one_div_pos.mpr pos).le,by norm_num⟩
    have nn := (F.mass j).1.trans (F.mass j).2
    rcases nn.eq_or_lt with hz|gt
    · rw [← hz]
      exact ⟨(one_div_pos.mpr pos).le,by norm_num⟩
    have rule := (Scale.low_rule gt (cut F j false) q).mp hh
    constructor
    · rw [le_div_iff₀ pos,mul_comm]
      exact rule.elim le_of_lt (fun h => h.2.le)
    rcases rule with lt|⟨hl,eq⟩
    · linarith only [mul_le_mul_of_nonneg_right le nn,lt]
    · linarith only [mul_lt_mul_of_pos_right (left hl).1 gt,eq]
  · intro j high
    have pos' := ((F.mass j).1.trans (F.mass j).2).lt_of_ne (fun h => high (.inl h.symm))
    rw [div_le_iff₀ pos,mul_comm]
    exact le_of_not_gt fun lt => high (.inr ((Scale.low_rule pos' (cut F j false) q).mpr (.inl lt)))

theorem ValidPattern.awake (v : ValidPattern F P σ τ) (hc : Clear F i) :
    Awake F (low F P) i := fun j hj h => (v.active j h).2.not_ge (hc j hj).1

theorem enabled_eq : enabled F i P false = true ↔ Awake F (low F P) i := by
  rw [enabled,decide_eq_true_eq]
  rfl

end ATSP.Local
