/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxLP
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constructing and normalizing an exact kernel witness -/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.BoxLP
open Finset Matrix

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {B : ℕ}
    {M : Matrix I J ℤ} {b : I → ℤ}
    [Fintype I] [Fintype J] {z : Col I J → ℚ}

theorem normalize (h : Zeroes M b B z) (hn : 0 ≤ z) (ht : 0 < t z) :
    ∃ w, Normal M b B w := by
  let d := ∑ a, z a
  have hd : 0 < d := ht.trans_le (single_le_sum (f := z) (fun a _ => hn a) (mem_univ (Sum.inl () : Col I J)))
  refine ⟨fun a => z a / d,fun a => div_nonneg (hn _) hd.le,?_,fun i => ?_⟩
  · simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hd.ne'
  · simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,h i,zero_mul]

omit [DecidableEq I] [DecidableEq J] [Fintype I] in
theorem value_dif {p q x : J → ℚ} (e : ∀ j, p j - q j = x j) :
    value M (p-q) = value M x := by rw [show p-q = x from funext e]

def lift (M : Matrix I J ℤ) (b : I → ℤ) (B : ℕ) (x : J → ℚ) : Col I J → ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun j => (B + x j)/2)
    (Sum.elim (fun j => (B - x j)/2) (fun i => b i - value M x i)))

theorem exists_normal {x : J → ℚ} (hx : ∀ i, value M x i ≤ (b i:ℚ))
    (hB : ∀ j, |x j| ≤ (B:ℚ)) : ∃ w, Normal M b B w := by
  let y := lift M b B x
  have eq (j) : p y j - q y j = x j := by
    change (B + x j)/2 - (B - x j)/2 = x j
    ring
  have he : Zeroes M b B y := by
    refine equations.mpr ⟨fun j => ?_,fun i => ?_⟩
    · change (B + x j)/2 + (B - x j)/2 = (B:ℚ) * 1
      ring
    · rw [value_dif eq]
      change value M x i + ((b i:ℚ) - value M x i) = b i * (1:ℚ)
      ring
  refine normalize he ?_ zero_lt_one
  rintro (u|j|j|i)
  · exact zero_le_one
  · exact div_nonneg (by linarith only [(abs_le.mp (hB j)).1] : 0 ≤ (B:ℚ) + x j) (show (0:ℚ) ≤ 2 by decide)
  · exact div_nonneg (sub_nonneg.mpr (abs_le.mp (hB j)).2) (show (0:ℚ) ≤ 2 by decide)
  · exact sub_nonneg.mpr (hx i)

omit [Fintype I] [Fintype J] in
theorem frame_size {k : ℕ} (hm : ∀ i j, |M i j| ≤ (2^k:ℤ))
    (hb : ∀ i, |b i| ≤ (2^k:ℤ)) (a : Col I J) (r : Row I J) :
    |frame M b (2^k) a r| ≤ (2^k:ℤ) := by
  have h : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
  rcases a with u|j|j|i <;> cases r <;>
    simp only [frame] <;> (try split_ifs) <;> simp [hm,hb,h]

end ATSP.Runtime.BoxLP
