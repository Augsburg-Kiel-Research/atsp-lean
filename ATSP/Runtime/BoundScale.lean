/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactBits
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-! # Clearing a rational inequality system with a common multiplier -/

@[expose] public section
namespace ATSP.Runtime.Bound
open Matrix Finset Compact

variable {I J : Type*} [Fintype I] [Fintype J] {k : ℕ}

def scaled (D : ℕ) (a : ℚ) : ℤ := a.num * (D / a.den : ℕ)

theorem scaled_eq {D : ℕ} {a : ℚ} (h : a.den ∣ D) :
    (scaled D a : ℚ) = D * a := by
  have he : a.num = (a.den : ℚ) * a := by
    rw [mul_comm]
    exact ((div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den : ℚ) ≠ 0)).mp a.num_div_den)
  rw [scaled,Int.cast_mul,Int.cast_natCast,he,mul_right_comm,← Nat.cast_mul,Nat.mul_div_cancel' h]

theorem scaled_bound {D h : ℕ} {a : ℚ} (hd : D ≤ 2^h) (ha : Bits a k) :
    |scaled D a| ≤ ((2^(k+h) : ℕ) : ℤ) := by
  have ht : (scaled D a).natAbs ≤ 2^(k+h) := by
    rw [scaled,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul ha.1 ((Nat.div_le_self _ _).trans hd)
  rw [← Int.natCast_natAbs]
  exact_mod_cast ht

def multiplier (A : Matrix I J ℚ) (b : I → ℚ) :=
  let f : (I × J) ⊕ I → ℚ := Sum.elim (fun p => A p.1 p.2) b
  ∏ t, (f t).den

def integerMatrix (A : Matrix I J ℚ) (b : I → ℚ) := A.map (scaled (multiplier A b))
def integerRhs (A : Matrix I J ℚ) (b : I → ℚ) (i : I) := scaled (multiplier A b) (b i)

theorem explicit_clear {A : Matrix I J ℚ} {b : I → ℚ} (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) :
    let h := k + k * (Fintype.card I * Fintype.card J + Fintype.card I)
    let M := integerMatrix A b
    let w := integerRhs A b
    (∀ i j, |M i j| ≤ ((2^h:ℕ):ℤ)) ∧ (∀ i, |w i| ≤ ((2^h:ℕ):ℤ)) ∧
    ∀ x : J → ℚ, (M.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (w i:ℚ)) ↔ A *ᵥ x ≤ b := by
  let f : (I × J) ⊕ I → ℚ := Sum.elim (fun p => A p.1 p.2) b
  let D := ∏ t, (f t).den
  have hD : 0 < (D:ℚ) := by
    have pos : 0 < D := prod_pos fun _ _ => Rat.den_pos _
    exact_mod_cast pos
  have dvd (t) : (f t).den ∣ D := dvd_prod_of_mem _ (mem_univ t)
  have bd : D ≤ 2^(k*(Fintype.card I * Fintype.card J + Fintype.card I)) := by
    calc
      D ≤ ∏ _t : (I × J) ⊕ I, (2:ℕ)^k := by
        apply prod_le_prod
        rintro (p|i) _
        · exact (ha _ _).2
        · exact (hb _).2
      _ = _ := by rw [prod_const,card_univ,Fintype.card_sum,Fintype.card_prod,← pow_mul]
  let M := A.map (scaled D)
  let w i := scaled D (b i)
  refine ⟨fun i j => scaled_bound bd (ha i j),fun i => scaled_bound bd (hb i),?_⟩
  have term (i j) : (M i j : ℚ) = D * A i j := scaled_eq (dvd (.inl (i,j)))
  have out (i) : (w i : ℚ) = D * b i := scaled_eq (dvd (.inr i))
  intro x
  have eq (i) : (M.map (Int.cast : ℤ → ℚ) *ᵥ x) i = D * (A *ᵥ x) i := by
    simp only [mulVec,dotProduct,map_apply,term,mul_assoc,mul_sum]
  exact ⟨fun h i => (mul_le_mul_iff_right₀ hD).mp
    ((eq i).symm.trans_le ((h i).trans_eq (out i))),fun h i =>
      (eq i).trans_le ((mul_le_mul_of_nonneg_left (h i) hD.le).trans_eq (out i).symm)⟩

theorem clear {A : Matrix I J ℚ} {b : I → ℚ} (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) :
    let h := k + k * (Fintype.card I * Fintype.card J + Fintype.card I)
    ∃ (M : Matrix I J ℤ) (w : I → ℤ),
      (∀ i j, |M i j| ≤ ((2^h:ℕ):ℤ)) ∧ (∀ i, |w i| ≤ ((2^h:ℕ):ℤ)) ∧
      ∀ x : J → ℚ, (M.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (w i:ℚ)) ↔ A *ᵥ x ≤ b := by
  exact ⟨integerMatrix A b,integerRhs A b,explicit_clear ha hb⟩

end ATSP.Runtime.Bound
