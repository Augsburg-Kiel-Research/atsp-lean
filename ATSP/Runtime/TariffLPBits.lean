/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TariffLPCoefficients
public import ATSP.Runtime.CompactBits
public import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

/-! # Binary coefficient bounds for the compact pricing problem

Every bound concerns the reduced numerator and denominator, including
the scalar product on the right hand side of the optimality constraint.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Prices.Compact.TariffLP
open Finset Matrix
open ATSP.Runtime.Compact (Bits)

theorem product_bits {a b : ℚ} {k m : ℕ} (ha : Bits a k) (hb : Bits b m) :
    Bits (a*b) (k+m) := by
  constructor
  · rw [Rat.num_mul,pow_add]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha.1 hb.1
  · rw [Rat.den_mul,pow_add]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul ha.2 hb.2)

universe u
variable {V : Type u} [DecidableEq V] {k m l : ℕ} {b : V → ℚ}

theorem matrix_bits (B : Finset V) (hb : ∀ i, Bits (b i) l)
    (x : Amount V) (r : Row V) (j : Col V) :
    Bits (matrix B b x r j) l := by
  rcases matrix_pattern B b x r j with h|⟨i,hi⟩
  · exact (Bits.unit h).mono (Nat.zero_le _)
  · rw [hi]
    exact (hb i).neg

variable [Fintype V] {c x : Amount V}

omit [DecidableEq V] in
theorem objective_bits (j : Col V) : Bits (objective V j) (Fintype.card V) := by
  have hh := objective_pattern j
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with eq|eq|eq <;> rw [eq]
  · exact Bits.zero _
  · exact Bits.one.neg.mono (Nat.zero_le _)
  · rw [← Nat.cast_add_one]
    apply Bits.neg
    unfold Bits
    rw [Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
    exact ⟨Nat.lt_two_pow_self,Nat.one_le_pow _ _ (by decide)⟩

omit [DecidableEq V] in
theorem cost_bits (hc : ∀ e, Bits (c e) k) (hx : ∀ e, Bits (x e) m) :
    Bits (c ⬝ᵥ x) ((k+m+1) * (Fintype.card V)^2) := by
  have hh := Bits.sum univ (fun e => c e * x e) (fun e => product_bits (hc e) (hx e))
  rw [card_univ,Fintype.card_prod,← pow_two] at hh
  exact hh

def rhsLength (n k m : ℕ) := k + (k+m+1) * n^2

omit [DecidableEq V] in
theorem rhs_bits (hc : ∀ e, Bits (c e) k) (hx : ∀ e, Bits (x e) m) (r : Row V) :
    Bits (rhs c x r) (rhsLength (Fintype.card V) k m) := by
  rcases rhs_pattern c x r with h|h|⟨e,h⟩ <;> rw [h]
  · exact Bits.zero _
  · exact (cost_bits hc hx).neg.mono (Nat.le_add_left _ _)
  · exact (hc e).mono (Nat.le_add_right _ _)

/-- A dense encoding bound. Each rational gets one sign bit and fixed
widths for the absolute numerator and positive denominator. -/
def denseBits (n l k m : ℕ) :=
  (2*n^6 + 6*n^5 + 6*n^4 + 5*n^3 + n^2 + n) * (2*(l+1)+1) +
  (2*n^3 + 4*n^2 + 1) * (2*(rhsLength n k m + 1)+1) +
  (n^3 + n^2 + n) * (2*(n+1)+1)

def length (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size + 1

theorem length_le {a : ℚ} (ha : Bits a k) : length a ≤ 2*(k+1)+1 := by
  have hh : (2:ℕ)^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  unfold length
  rw [two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.size_le.mpr (ha.1.trans_lt hh))
    (Nat.size_le.mpr (ha.2.trans_lt hh))) _

theorem dense_bits (B : Finset V) (hb : ∀ i, Bits (b i) l)
    (hc : ∀ e, Bits (c e) k) (hx : ∀ e, Bits (x e) m) :
    (∑ p : Row V × Col V, length (matrix B b x p.1 p.2)) +
      (∑ r, length (rhs c x r)) + (∑ j, length (objective V j)) ≤
        denseBits (Fintype.card V) l k m := by
  unfold denseBits
  rw [← dense_size V,← (size V).1,← (size V).2]
  have block {I : Type u} [Fintype I] (f : I → ℚ) {h : ℕ} (hf : ∀ i, Bits (f i) h) :
      (∑ i, length (f i)) ≤ Fintype.card I * (2*(h+1)+1) := by
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => length_le (hf i))
  exact Nat.add_le_add (Nat.add_le_add
    (block (fun p : Row V × Col V => matrix B b x p.1 p.2) (fun _ => matrix_bits B hb x _ _))
    (block _ (rhs_bits hc hx))) (block (objective V) objective_bits)

end ATSP.Prices.Compact.TariffLP
