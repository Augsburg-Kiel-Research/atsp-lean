/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Laminar
public import ATSP.Network.Portions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A compact linear objective for laminar pricing -/

@[expose] public section
namespace ATSP.Prices.Compact
open Matrix Finset Network.Portions

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
    {b : V → ℚ} {c x : Amount V} {z : Col B → ℚ}

/-- A column for each terminal t. Heights are nonnegative, vanish on B
and attain their maximum at t. Only the support arcs carry a cost constraint.
The remaining ordered pairs enter the secondary objective. -/
structure Point (V : Type*) where
  height : V → V → ℚ
  cross : V → V × V → ℚ
  π : V → ℚ

def fee (p : Point V) :=
  ((Fintype.card V : ℚ) + 1) * (∑ v, ∑ t, p.height t v) + ∑ e, ∑ t, p.cross t e

structure Fits (B : Finset V) (b : V → ℚ) (c x : Amount V) (p : Point V) : Prop where
  nn : ∀ t v, 0 ≤ p.height t v
  top : ∀ t v, p.height t v ≤ p.height t t
  zero : ∀ t v, v ∈ B → p.height t v = 0
  pos : ∀ t e, 0 ≤ p.cross t e
  up : ∀ t e, p.height t e.2 - p.height t e.1 ≤ p.cross t e
  arc : ∀ e, 0 < x e → (∑ t, p.cross t e) + (p.π e.1 - p.π e.2) ≤ c e
  opt : c ⬝ᵥ x ≤ (∑ t, p.height t t) + ∑ v, b v * p.π v

def penalty (Y : Shore B → ℚ) := ∑ S, Y S * weight S.val

theorem reward_eq (z : Col B → ℚ) : reward B ⬝ᵥ z = -penalty (z ∘ Sum.inl) := by
  simp [dotProduct,Fintype.sum_sum_type,reward,penalty,mul_comm]

theorem expand (S : Finset V) :
    weight S = (Fintype.card V + (1:ℚ)) * (∑ v, if v ∈ S then (1:ℚ) else 0) +
      ∑ e : V × V, enters S e := by
  have he : ∑ e : V × V, enters S e =
      ((Fintype.card V : ℚ) - S.card) * S.card := by
    rw [Fintype.sum_prod_type]
    have hi (u : V) : ∑ v, enters S (u,v) = if u ∉ S then (S.card : ℚ) else 0 := by
      by_cases hu : u ∈ S <;> simp [hu,enters]
    simp only [hi]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hd : univ.filter (fun v => v ∉ S) = univ \ S := by ext; simp
    rw [hd,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  rw [he,← sum_filter,show univ.filter (· ∈ S) = S by ext; simp]
  simp only [weight,sum_const,nsmul_eq_mul,mul_one]
  ring

theorem separate (Y : Shore B → ℚ) :
    penalty Y = (Fintype.card V + (1:ℚ)) *
      (∑ v, ∑ S, if v ∈ S.val then Y S else 0) + ∑ e, ∑ S, Y S * enters S.val e := by
  simp only [penalty,expand,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · rw [sum_comm (s := (univ : Finset V))]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring
  · exact sum_comm

noncomputable def owner (S : Shore B) : V := S.property.1.choose

noncomputable def pack (z : Col B → ℚ) : Point V where
  height t v := ∑ S : Shore B, if owner S = t ∧ v ∈ S.val then z (.inl S) else 0
  cross t e := ∑ S : Shore B, if owner S = t then z (.inl S) * enters S.val e else 0
  π := z ∘ Sum.inr

theorem packed_height (z : Col B → ℚ) (v : V) :
    ∑ t, (pack z).height t v = ∑ S : Shore B, if v ∈ S.val then z (.inl S) else 0 := by
  simp only [pack,ite_and]
  rw [sum_comm]
  simp

theorem packed_cross (z : Col B → ℚ) (e : V × V) :
    ∑ t, (pack z).cross t e = ∑ S : Shore B, z (.inl S) * enters S.val e := by
  simp only [pack]
  rw [sum_comm]
  simp

theorem packed_fee (z : Col B → ℚ) :
    fee (pack z) = penalty (z ∘ Sum.inl) := by
  simp only [fee,packed_height,packed_cross,separate,Function.comp_apply]

end ATSP.Prices.Compact
