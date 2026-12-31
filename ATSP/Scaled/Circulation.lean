/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Recover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The scaled fractional circulation with labelled fixed transitions -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

namespace Ledger
variable (D : Ledger x T σ τ)

def load (k : Key V n) := σ * (D.p k.1).load k.2

theorem loads : D.line.Loads D.load := by
  intro o w
  refine (D.weighted o (fun _ => w)).trans ?_
  unfold localSum
  rw [Fintype.sum_prod_type (α₁ := Fin n)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_mul,← mul_sum]
  cases o
  · rfl
  · exact congrArg (fun z => σ * z * w (i,g)) ((D.p i).gates g).symm

theorem load_bounds (k : Key V n) : 0 ≤ D.load k ∧ D.load k ≤ 1 :=
  ⟨mul_nonneg D.pos.le (sum_nonneg fun q _ => (D.p k.1).arrive_nn q k.2),
    (mul_le_mul_of_nonneg_left ((D.p k.1).limit k.2) D.pos.le).trans_eq D.unit⟩

def fixed (k : Key V n) : Bool := decide (k.2 = .inl none)

set_option synthInstance.maxSize 512 in
def gates : Gates (Place V D.Label (n+n)) D.E (Key V n) :=
  D.line.gates (fixed := fixed) (conserved D.zero D.feasible D.full σ) D.loads
    (fun _ => mul_nonneg D.pos.le (portion_nn _ _ _)) D.load_bounds (by
      intro k h
      rw [load,of_decide_eq_true h,Local.Plan.load,(D.p _).compulsory,D.unit])

theorem valid {a : D.Label} (h : 0 < D.line.amount a) :
    0 < a.2.val ∧ a.2.val ≤ x a.1 := active (pos_of_mul_pos_right h D.pos.le)

theorem supported (a : D.Label) (h : 0 < D.line.amount a) : 0 < x (D.line.arc a) :=
  (D.valid h).1.trans_le (D.valid h).2

end Ledger

end ATSP.Scaled
