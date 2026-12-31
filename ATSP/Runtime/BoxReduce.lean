/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxWitness
public import ATSP.Runtime.BoundOptimum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # Exact reduction from rational feasibility to a normalized integer kernel -/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.BoxLP
open Finset Matrix Compact

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {k : ℕ}
    [Fintype I] [Fintype J] {A : Matrix I J ℚ} {b : I → ℚ}

def width (m n k : ℕ) := k + k * (m*n + m) + Bound.length m n k

def radius (I J : Type*) [Fintype I] [Fintype J] (k : ℕ) :=
  (2:ℕ) ^ width (Fintype.card I) (Fintype.card J) k

def data (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) :=
  frame (Bound.integerMatrix A b) (Bound.integerRhs A b) (radius I J k)

def Witness (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) (z : Col I J → ℚ) :=
  Normal (Bound.integerMatrix A b) (Bound.integerRhs A b) (radius I J k) z

variable (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k)
include ha hb

theorem data_bits (a : Col I J) (r : Row I J) :
    |data A b k a r| ≤ (2:ℤ)^width (Fintype.card I) (Fintype.card J) k := by
  obtain ⟨hm,hw,_⟩ := Bound.explicit_clear ha hb
  have he : (((2^(k+k*(Fintype.card I*Fintype.card J + Fintype.card I))) : ℕ) : ℤ)
      ≤ (2:ℤ)^width (Fintype.card I) (Fintype.card J) k := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _)
  exact frame_size (fun i j => (hm i j).trans he) (fun i => (hw i).trans he) a r

theorem complete {x : J → ℚ} (hx : A *ᵥ x ≤ b) : ∃ z, Witness A b k z := by
  obtain ⟨y,hy,d,p,hd,_,hp,eq⟩ := Bound.feasible ha hb hx
  obtain ⟨_,_,clear⟩ := Bound.explicit_clear ha hb
  refine exists_normal (x := y) (fun i => (clear y).mpr hy i) ?_
  intro j
  have hd' : (1:ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have he : (2:ℕ) ^ Bound.length (Fintype.card I) (Fintype.card J) k ≤ radius I J k :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  have hp' : |(p j:ℚ)| ≤ radius I J k := by
    exact_mod_cast (hp j).trans (Int.ofNat_le.mpr he)
  rw [eq,abs_div,abs_of_pos (zero_lt_one.trans_le hd')]
  exact (div_le_self (abs_nonneg _) hd').trans hp'

theorem sound {z : Col I J → ℚ} (hz : Witness A b k z) : A *ᵥ get z ≤ b := by
  obtain ⟨_,_,clear⟩ := Bound.explicit_clear ha hb
  exact (clear _).mp (fun i => read hz i)

theorem iff_witness : (∃ x, A *ᵥ x ≤ b) ↔ ∃ z, Witness A b k z :=
  ⟨fun ⟨_,h⟩ => complete ha hb h,fun ⟨_,h⟩ => ⟨_,sound ha hb h⟩⟩

end ATSP.Runtime.BoxLP
