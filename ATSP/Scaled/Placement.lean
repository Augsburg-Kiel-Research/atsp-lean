/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Arms
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Moving the charges on used wires to the incident gates -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

set_option synthInstance.maxSize 512
namespace Ledger
variable (D : Ledger x T σ τ)
structure Placement (z : D.E ⊕ Key V n → ℚ) where
  start : Key V n → V
  stop : Key V n → V
  into : ∀ i g, (D.line.wire i).2 = .inr g → z (.inl i) ≠ 0 → start g = D.right i
  fromGate : ∀ i g, (D.line.wire i).1 = .inr g → z (.inl i) ≠ 0 → stop g = D.left i

def circuit (c : V → V → ℚ) (a b : V → Key V n → ℚ) (v : Key V n → ℚ) :=
  D.gates.circuit (D.wirePrice c a b) v

variable {D} {z : D.E ⊕ Key V n → ℚ}
    {c : V → V → ℚ} {a b : V → Key V n → ℚ} {v : Key V n → ℚ}

theorem placement (hz : (D.circuit c a b v).Rounding z) (r : V) :
    Nonempty (D.Placement z) := by
  obtain ⟨s,t,hs,ht,_⟩ := Gates.positions (A := D.gates) hz r D.left D.right
  exact ⟨⟨s,t,hs,ht⟩⟩

theorem assign_arm (hz : (D.circuit c a b v).Rounding z) (p : D.Placement z)
    (o : Bool) (f : V → Key V n → ℚ) :
    ∑ e, D.fee o f e * z (.inl e) =
      ∑ g, f (if o then p.stop g else p.start g) g * z (.inr g) := by
  let d := fun e => if o then (D.line.wire e).1 else (D.line.wire e).2
  let w := fun g => f (if o then p.stop g else p.start g) g
  have he (g) : throughput d (z ∘ Sum.inl) g = z (.inr g) := by
    cases o
    · exact (Gates.labels (A := D.gates) hz g).2.1
    · exact (Gates.labels (A := D.gates) hz g).2.2.1
  have h := through_cost d (z ∘ Sum.inl) w
  simp only [he,Function.comp_apply] at h
  convert h using 1
  · refine sum_congr rfl fun e _ => ?_
    by_cases hn : z (.inl e) = 0
    · simp [hn]
    rw [mul_comm]
    cases o
    · cases hw : (D.line.wire e).2 with
      | inl u => simp [d,fee,arm,hw]
      | inr g => simp [d,fee,arm,hw,w,p.into e g hw hn]
    · cases hw : (D.line.wire e).1 with
      | inl u => simp [d,fee,arm,hw]
      | inr g => simp [d,fee,arm,hw,w,p.fromGate e g hw hn]
  · exact sum_congr rfl fun _ _ => mul_comm _ _

def credit (p : D.Placement z) (a b : V → Key V n → ℚ) (v : Key V n → ℚ) (g : Key V n) :=
  a (p.start g) g + b (p.stop g) g + v g

theorem reassigned (hz : (D.circuit c a b v).Rounding z) (p : D.Placement z) :
    (D.circuit c a b v).bill z =
      (∑ e, charge c (D.left e) (D.leg e) * z (.inl e)) +
      ∑ g, credit p a b v g * z (.inr g) := by
  rw [Circuit.bill,Fintype.sum_sum_type]
  change (∑ e, D.wirePrice c a b e * z (.inl e)) + (∑ g, v g * z (.inr g)) = _
  simp only [wirePrice,credit,add_mul,sum_add_distrib,assign_arm hz p,Bool.false_eq_true,
    ite_false,ite_true,add_assoc]

end Ledger

end ATSP.Scaled
