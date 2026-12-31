/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Shorten
public import ATSP.Runtime.Wire
public import ATSP.Runtime.Dimensions
public import ATSP.Scaled.Tour
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A bounded expansion of every rounded tour network -/

set_option synthInstance.maxSize 1024
@[expose] public section
noncomputable section
namespace ATSP.Runtime
open Scaled Deletion Network Finset

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin n → Tariff V} {z : D.E ⊕ Key V n → ℚ}

def lengthCap (v : ℕ) := (v + 1) * v + 1

theorem bounded_render (hn : ∀ S, 0 ≤ Y S) {p : D.Placement z} (w : Rendering p a) :
    ∃ r : Rendering p a, ∀ e, z e ≠ 0 → (r.walks e).length ≤ lengthCap (Fintype.card V) := by
  have one (k : Key V n) : ∃ l, z (.inr k) ≠ 0 →
      Path.Route x (f k.1).zone (p.start k) (p.stop k) l ∧
      (p.start k :: w.gates k).toFinset ⊆ (p.start k :: l).toFinset ∧
      charge (Path.toll Y) (p.start k) l ≤ Ledger.allowance p a k ∧
      l.length ≤ lengthCap (Fintype.card V) := by
    by_cases h : z (.inr k) = 0
    · exact ⟨[],fun hh => (hh h).elim⟩
    obtain ⟨l,hl,sub,le,len⟩ := short_toll hn (w.route k h)
    exact ⟨l,fun _ => ⟨hl,sub,le.trans (w.bound k h),Nat.le_succ_of_le len⟩⟩
  choose L hl using one
  let r : Rendering p a := ⟨L,fun k h => (hl k h).1,fun k h => (hl k h).2.2.1,
    fun k h e => (w.visit k h e).trans (hl k h).2.1⟩
  refine ⟨r,?_⟩
  rintro (e|k) h
  · exact (wire_length D e).trans (Nat.succ_pos _)
  · exact (hl k h).2.2.2

def expansionCap (v m k : ℕ) := Dimensions.arcs v * (lengthCap v * (k*m+1))

theorem bounded_expansion {S : Finset V} (F : Control f S) (hn : ∀ T, 0 ≤ Y T)
    {k m : ℕ} (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (hz : (D.program (Path.toll Y) a).Rounding z) (p : D.Placement z)
    (ht : ∀ i, (a i).Covers (D.p i) (f i)) :
    ∃ w : Rendering p a, (∑ e, ((w.walks e).length : ℚ) * z e) ≤
      (expansionCap (Fintype.card V) m k : ℚ) := by
  obtain ⟨w⟩ := render hz p ht
  obtain ⟨r,len⟩ := bounded_render hn w
  refine ⟨r,?_⟩
  let v := Fintype.card V
  have hh (e) : ((r.walks e).length : ℚ) * z e ≤ ((lengthCap v * (k*m+1) : ℕ) : ℚ) := by
    by_cases he : z e = 0
    · rw [he,mul_zero]
      exact Nat.cast_nonneg _
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr (len e he)) (multiplicity_bound D hx hs hz e)
      (hz.nn e) (Nat.cast_nonneg _)
  refine (sum_le_sum fun e _ => hh e).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,expansionCap,Nat.cast_mul (Dimensions.arcs _)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Dimensions.tour F D).2) (Nat.cast_nonneg (α := ℚ) (lengthCap v * (k*m+1)))

end ATSP.Runtime
