/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactBits
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-! # A common denominator for feasible integer inequality systems

The basic solution theorem applies Cramer's rule to the Gram matrix of
an independent support in nonnegative equality form. We convert the
factorial bound to polynomial binary length and return the corresponding
rational vector with an explicit positive common denominator.
-/

@[expose] public section
namespace ATSP.Runtime.Bound
open Finset Matrix Compact

def integerLength (m n k : ℕ) :=
  let d := 2*n+m
  d*d + (m+(k+1)*2+1)*d

theorem cramer_pow (m n k : ℕ) :
    (2*n+m).factorial * (m * (2^k+1)^2 + 1)^(2*n+m) ≤ 2^integerLength m n k := by
  have next (a : ℕ) : 2^a+1 ≤ 2^(a+1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
  let d := 2*n+m
  have hf : d.factorial ≤ (2^d)^d :=
    (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d)
  have he : m * (2^k+1)^2 + 1 ≤ 2^(m+(k+1)*2+1) := by
    refine le_trans ?_ (next _)
    rw [pow_add,pow_mul]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (next k) _)) _
  change d.factorial * _^d ≤ 2^(d*d + (m+(k+1)*2+1)*d)
  rw [pow_add (2:ℕ),pow_mul (2:ℕ),pow_mul (2:ℕ)]
  exact Nat.mul_le_mul hf (Nat.pow_le_pow_left he d)

theorem quotient_bits {a d : ℤ} {k : ℕ} (hd : 0 < d) (hu : d ≤ ((2^k:ℕ):ℤ))
    (ha : |a| ≤ ((2^k:ℕ):ℤ)) : Bits ((a:ℚ)/d) k := by
  rw [← Rat.divInt_eq_div]
  constructor
  · rw [Rat.num_divInt,Int.sign_eq_one_of_pos hd,one_mul]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rw [← Int.natCast_natAbs] at ha
    exact_mod_cast ha
  · rw [Rat.den_divInt,ite_eq_right hd.ne']
    exact (Nat.div_le_self _ _).trans (by omega)

variable {I J : Type*} [Fintype I] [Fintype J] {k : ℕ}

omit [Fintype I] in
theorem cast_solution {M : Matrix I J ℤ} {w : I → ℤ} {p : J → ℤ} {d : ℤ}
    (hd : 0 < d) (hp : M *ᵥ p ≤ d • w) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (p j:ℚ) / d) ≤ fun i => (w i:ℚ) := by
  intro i
  have hh : (∑ j, M i j * p j) ≤ d * w i := hp i
  simp only [mulVec,dotProduct,map_apply,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast hd : (0:ℚ) < d),mul_comm (w i:ℚ)]
  exact_mod_cast hh

/-- An explicit witness with the same denominator in every coordinate. -/
def Common (x : J → ℚ) (k : ℕ) : Prop :=
  ∃ (d : ℤ) (p : J → ℤ), 0 < d ∧ d ≤ ((2^k:ℕ):ℤ) ∧
    (∀ j, |p j| ≤ ((2^k:ℕ):ℤ)) ∧ ∀ j, x j = (p j:ℚ) / d

omit [Fintype J] in
theorem Common.bits {x : J → ℚ} (h : Common x k) (j : J) : Bits (x j) k := by
  obtain ⟨d,p,hd,hu,hp,he⟩ := h
  rw [he]
  exact quotient_bits hd hu (hp j)

theorem integer {M : Matrix I J ℤ} {w : I → ℤ}
    (hm : ∀ i j, |M i j| ≤ ((2^k:ℕ):ℤ)) (hw : ∀ i, |w i| ≤ ((2^k:ℕ):ℤ))
    {x : J → ℚ} (hx : M.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (w i:ℚ)) :
    ∃ z, (M.map (Int.cast : ℤ → ℚ) *ᵥ z ≤ fun i => (w i:ℚ)) ∧
      Common z (integerLength (Fintype.card I) (Fintype.card J) k) := by
  obtain ⟨d,p,hd,hp,hu,hv⟩ := Matrix.exists_int_mulVec_le hm hw hx
  have bound := Int.ofNat_le.mpr (cramer_pow (Fintype.card I) (Fintype.card J) k)
  exact ⟨_,cast_solution hd hp,d,p,hd,hu.trans bound,fun j => (hv j).trans bound,fun _ => rfl⟩

end ATSP.Runtime.Bound
