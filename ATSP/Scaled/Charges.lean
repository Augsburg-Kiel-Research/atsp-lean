/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Contacts
public import ATSP.Scaled.Tariff
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The movement rule preserves the total price for each integral solution -/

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

def entry (a : Fin n → Tariff V) (v : V) (k : Key V n) := (a k.1).enter v k.2
def exitCost (a : Fin n → Tariff V) (v : V) (k : Key V n) := (a k.1).leave v k.2
def centerCost (a : Fin n → Tariff V) (k : Key V n) := (a k.1).central k.2

def program (c : V → V → ℚ) (a : Fin n → Tariff V) :=
  D.circuit c (entry a) (exitCost a) (centerCost a)

theorem cost (c : V → V → ℚ) (a : Fin n → Tariff V) :
    (D.program c a).bill (D.program c a).mass =
      σ * price c x + ∑ i, (a i).total (D.p i) σ := by
  rw [program,circuit,invoice,Fintype.sum_prod_type (α₁ := Fin n)]
  simp only [Tariff.total,sum_add_distrib,localSum,side,Bool.false_eq_true,ite_false,ite_true,
    entry,exitCost,centerCost,load,add_assoc]

variable {D} {z : D.E ⊕ Key V n → ℚ} {c : V → V → ℚ} {a : Fin n → Tariff V}

def used (z : D.E ⊕ Key V n → ℚ) (i : Fin n) : Bool := decide (z (.inr (i,swing V)) ≠ 0)

theorem core_used (hz : (D.program c a).Rounding z) (i : Fin n) :
    z (.inr (i,core V)) = 1 :=
  (Gates.labels (A := D.gates) hz _).1 rfl

theorem used_one (hz : (D.program c a).Rounding z) {k : Key V n} (hk : z (.inr k) ≠ 0) :
    z (.inr k) = 1 := by
  have he := (Gates.labels (A := D.gates) hz k).2.2.2
  obtain ⟨j,hj⟩ := hz.integral (.inr k)
  rw [hj] at hk he ⊢
  have hu : j ≤ 1 := by exact_mod_cast he
  have h : j ≠ 0 := by exact_mod_cast hk
  rw [show j = 1 by omega,Nat.cast_one]

theorem transfer_zero (hz : (D.program c a).Rounding z) (i : Fin n) :
    ∑ g, (a i).shift (used (D := D) z i) g * z (.inr (i,g)) = 0 := by
  by_cases hm : (a i).move && used (D := D) z i
  · have hs : z (.inr (i,swing V)) ≠ 0 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hm).2
    simp only [Tariff.shift,hm,ite_true,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq',mem_univ,used_one hz hs,core_used hz]
    simp
  simp [Tariff.shift,hm]

def allowance (p : D.Placement z) (a : Fin n → Tariff V) (k : Key V n) :=
  credit p (entry a) (exitCost a) (centerCost a) k + (a k.1).shift (used (D := D) z k.1) k.2

theorem bill (hz : (D.program c a).Rounding z) (p : D.Placement z) :
    (D.program c a).bill z =
      (∑ e, charge c (D.left e) (D.leg e) * z (.inl e)) +
      ∑ g, allowance p a g * z (.inr g) := by
  rw [program,reassigned hz p]
  simp only [allowance,add_mul,sum_add_distrib]
  have h : ∑ k : Key V n, (a k.1).shift (used (D := D) z k.1) k.2 * z (.inr k) = 0 := by
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun i _ => transfer_zero hz i
  rw [h,add_zero]

end Ledger

end ATSP.Scaled
