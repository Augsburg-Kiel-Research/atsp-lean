/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactBits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded signed inequalities as a nonnegative homogeneous system

For each signed variable, impose p + q = B t and interpret p − q as
t times the signed value. The slack equations imply that every entry
would vanish at t = 0. Normalization therefore forces t > 0 even when
the unbounded polyhedron contains lines. Empty row and column types
are allowed.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.BoxLP
open Finset Matrix

abbrev Col (I J : Type*) := Unit ⊕ J ⊕ J ⊕ I
abbrev Row (I J : Type*) := J ⊕ I

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {B : ℕ}
    {M : Matrix I J ℤ} {b : I → ℤ}

def frame (M : Matrix I J ℤ) (b : I → ℤ) (B : ℕ) : Col I J → Row I J → ℤ
  | .inl _, .inl _ => -(B:ℤ)
  | .inl _, .inr i => -b i
  | .inr (.inl k), .inl j => if k = j then 1 else 0
  | .inr (.inr (.inl k)), .inl j => if k = j then 1 else 0
  | .inr (.inr (.inr _)), .inl _ => 0
  | .inr (.inl k), .inr i => M i k
  | .inr (.inr (.inl k)), .inr i => -M i k
  | .inr (.inr (.inr k)), .inr i => if k = i then 1 else 0

def t (z : Col I J → ℚ) := z (.inl ())
def p (z : Col I J → ℚ) (j : J) := z (.inr (.inl j))
def q (z : Col I J → ℚ) (j : J) := z (.inr (.inr (.inl j)))
def slack (z : Col I J → ℚ) (i : I) := z (.inr (.inr (.inr i)))
def get (z : Col I J → ℚ) (j : J) := (p z j - q z j) / t z

variable [Fintype I] [Fintype J] {z : Col I J → ℚ}

def Zeroes (M : Matrix I J ℤ) (b : I → ℤ) (B : ℕ) (z : Col I J → ℚ) :=
  ∀ r, ∑ j, (frame M b B j r : ℚ) * z j = 0

def Normal (M : Matrix I J ℤ) (b : I → ℤ) (B : ℕ) (z : Col I J → ℚ) :=
  0 ≤ z ∧ ∑ j, z j = 1 ∧ Zeroes M b B z

def value (M : Matrix I J ℤ) (x : J → ℚ) (i : I) := ∑ j, (M i j : ℚ) * x j

theorem equations :
    Zeroes M b B z ↔
      (∀ j, p z j + q z j = (B:ℚ) * t z) ∧
      (∀ i, value M (p z - q z) i + slack z i = (b i:ℚ) * t z) := by
  have hc (j : J) : (∑ a, (frame M b B a (.inl j) : ℚ) * z a) =
      -(B:ℚ) * t z + (p z j + q z j) := by
    simp [Fintype.sum_sum_type,frame,t,p,q,ite_mul]
  have hr (i : I) : (∑ a, (frame M b B a (.inr i) : ℚ) * z a) =
      -(b i:ℚ) * t z + (value M (p z - q z) i + slack z i) := by
    simp [Fintype.sum_sum_type,frame,t,p,q,slack,value,ite_mul,mul_sub,sum_sub_distrib]
    ring
  rw [Zeroes,Sum.forall]
  simp only [hc,hr,neg_mul,neg_add_eq_zero]
  exact and_congr (forall_congr' fun _ => eq_comm) (forall_congr' fun _ => eq_comm)

theorem positive (h : Normal M b B z) : 0 < t z := by
  obtain ⟨hc,hr⟩ := equations.mp h.2.2
  have nn : 0 ≤ t z := h.1 _
  by_contra! hle
  have he := le_antisymm hle nn
  have zero (j) : p z j = 0 ∧ q z j = 0 := by
    have hh := hc j
    rw [he,mul_zero] at hh
    exact (add_eq_zero_iff_of_nonneg (show 0 ≤ p z j from h.1 _)
      (show 0 ≤ q z j from h.1 _)).mp hh
  have hs (i) : slack z i = 0 := by
    simpa [he,value,fun j => (zero j).1,fun j => (zero j).2] using hr i
  apply zero_ne_one (α := ℚ)
  refine Eq.trans (Eq.symm (sum_eq_zero ?_)) h.2.1
  rintro (⟨⟩|j|j|i) _
  · exact he
  · exact (zero j).1
  · exact (zero j).2
  · exact hs i

theorem read (h : Normal M b B z) (i : I) : value M (get z) i ≤ (b i:ℚ) := by
  have hr := (equations.mp h.2.2).2 i
  have le : value M (p z - q z) i ≤ (b i:ℚ) * t z :=
    (le_add_of_nonneg_right (show 0 ≤ slack z i from h.1 _)).trans_eq hr
  rw [← div_le_iff₀ (positive h)] at le
  simpa only [value,Pi.sub_apply,div_eq_mul_inv,sum_mul,mul_assoc,get] using le

end ATSP.Runtime.BoxLP
