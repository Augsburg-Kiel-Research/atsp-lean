/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoundCramer
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Explicit common denominator in a uniquely solved kernel

The homogeneous solver fixes a minimal support, then solves a signed
linear system with one extra row prescribing the sum. Uniqueness lets
the Cramer bound apply to the exact vector returned by elimination.
-/

@[expose] public section
namespace ATSP.Runtime.BoxLP.Kernel
open Finset Matrix

variable {I J : Type} {k : ℕ}

abbrev Signed (J : Type) := Option J ⊕ Option J

def column (M : I → J → ℤ) : Option J → I → ℤ
  | none => fun _ => 1
  | some j => fun i => M i j

def target (J : Type) : Option J → ℤ
  | none => 1
  | some _ => 0

def system (M : I → J → ℤ) : Matrix (Signed J) I ℤ :=
  Matrix.of <| Sum.elim (column M) (fun j => -column M j)

def right (J : Type) : Signed J → ℤ := Sum.elim (target J) (-target J)

theorem system_bound {M : I → J → ℤ} (hm : ∀ i j, |M i j| ≤ (2:ℤ)^k)
    (r : Signed J) (i : I) : |system M r i| ≤ ((2^k:ℕ):ℤ) := by
  have one : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  rcases r with (_|j)|(_|j) <;> simp [system,column,one,hm]

theorem right_bound (J : Type) (k : ℕ) (r : Signed J) :
    |right J r| ≤ ((2^k:ℕ):ℤ) := by
  have one : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
  have nn : (0:ℤ) ≤ 2^k := zero_le_one.trans one
  rw [Nat.cast_pow,Nat.cast_ofNat]
  rcases r with (_|j)|(_|j) <;> simp [right,target,one,nn]

def length (m n k : ℕ) := Bound.integerLength ((m+1)+(m+1)) n k

variable [Fintype I]

def Equations (M : I → J → ℤ) (x : I → ℚ) : Prop :=
  (∑ i, x i) = 1 ∧ ∀ j, ∑ i, (M i j:ℚ) * x i = 0

theorem system_iff {M : I → J → ℤ} {x : I → ℚ} :
    (system M).map (Int.cast : ℤ → ℚ) *ᵥ x ≤ (fun r => (right J r:ℚ)) ↔ Equations M x := by
  have pos (j : Option J) :
      ((system M).map (Int.cast : ℤ → ℚ) *ᵥ x) (.inl j) =
        ∑ i, (column M j i:ℚ) * x i := rfl
  have neg (j : Option J) :
      ((system M).map (Int.cast : ℤ → ℚ) *ᵥ x) (.inr j) =
        -∑ i, (column M j i:ℚ) * x i := by
    simp [system,mulVec,dotProduct]
  constructor
  · intro h
    have eq (j : Option J) : ∑ i, (column M j i:ℚ) * x i = (target J j:ℚ) := by
      refine le_antisymm ((pos j).symm.trans_le (h _)) ?_
      apply neg_le_neg_iff.mp
      have hh := h (.inr j)
      rw [neg] at hh
      simpa only [right,Sum.elim_inr,Pi.neg_apply,Int.cast_neg] using hh
    exact ⟨by simpa [column,target] using eq none,
      fun j => by simpa [column,target] using eq (some j)⟩
  · intro h r
    have eq (j : Option J) : ∑ i, (column M j i:ℚ) * x i = (target J j:ℚ) := by
      cases j <;> simp [column,target,h.1,h.2]
    cases r with
    | inl j => rw [pos,eq]; exact le_rfl
    | inr j => rw [neg,eq]; simp [right]

theorem common [Fintype J] {M : I → J → ℤ} {x : I → ℚ}
    (hm : ∀ i j, |M i j| ≤ (2:ℤ)^k) (hx : Equations M x)
    (hu : ∀ y, Equations M y → y = x) :
    Bound.Common x (length (Fintype.card J) (Fintype.card I) k) := by
  obtain ⟨y,hy,hc⟩ := Bound.integer (system_bound hm) (right_bound J k)
    (system_iff.mpr hx)
  rw [hu y (system_iff.mp hy)] at hc
  simpa only [Signed,Fintype.card_sum,Fintype.card_option,length] using hc

end ATSP.Runtime.BoxLP.Kernel
