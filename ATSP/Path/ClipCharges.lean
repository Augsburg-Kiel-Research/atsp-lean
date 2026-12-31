/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ClipFlow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Charging the two ends of an open wire independently -/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted.Clip
open Finset Network
variable {U E G V : Type*} [Fintype E] [Fintype G] [DecidableEq G]
variable {A : Gates U E G} (D : Clip V A) (a b : E → ℚ)

def billed : Joint E G → ℚ
  | .inl e => D.cost e + b e + if D.cut e then 0 else a e
  | .inr (.inl e) => if D.cut e then a e else 0
  | .inr (.inr g) => D.gate g

theorem charges (z : Joint E G → ℚ) :
    (∑ e, D.billed a b e * z e) =
      (∑ e, D.cost e * left z e) + (∑ e, a e * D.right z e) +
      (∑ e, b e * left z e) + ∑ g, D.gate g * gateFlow z g := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun e _ => ?_)
  simp only [billed,left,right]
  split <;> ring

theorem fractional :
    (∑ e, D.billed a b e * D.part.mass e) =
      (∑ e, D.cost e * A.amount e) + (∑ e, a e * A.amount e) +
      (∑ e, b e * A.amount e) + ∑ g, D.gate g * A.load g := by
  rw [charges]
  have hr (e : E) : D.right D.part.mass e = A.amount e := by
    simp only [right,part,flow]
    split <;> rfl
  simp only [hr]
  rfl

variable {D} {z : Joint E G → ℚ}

theorem departed (h : D.Free z) (g : G) (e : E) (he : (A.wire e).1 = .inr g)
    (hu : left z e ≠ 0) : gateFlow z g ≠ 0 :=
  ((label_for (d := fun e => (A.wire e).1) (left_int h) he hu).trans_eq (left_load h g)).ne'

theorem unit_gate (h : D.Free z) {g : G} (hg : gateFlow z g ≠ 0) : gateFlow z g = 1 := by
  have he := one h g
  obtain ⟨j,hj⟩ := h.1.1 (.inr (.inr g))
  change gateFlow z g = _ at hj
  rw [hj] at hg he ⊢
  have hu : j ≤ 1 := by exact_mod_cast he
  have h : j ≠ 0 := by exact_mod_cast hg
  rw [show j = 1 by omega,Nat.cast_one]

end ATSP.Path.Rooted.Clip
