/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Expand
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Constructing the actual gate walks after integral rounding -/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Expand
open Finset Prices Deletion Scaled Network

variable {V : Type*} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B : Finset V} {Y : Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin n → Tariff V} {z : D.E ⊕ Key V n → ℚ}
    {vs : List V} {edge : V → V → ℚ}

def gateWalk (vs : List V) (edge : V → V → ℚ) (p : D.Placement z)
    (a : Fin n → Tariff V) (k : Key V n) :=
  let host := if (a k.1).move && decide (z (.inr (k.1,swing V)) ≠ 0) then swing V else core V
  let H := f k.1
  expand vs x H.zone edge H.i H.j H.l (p.start k) (p.stop k) (decide (k.2 = host))

variable (full : ∀ i, i ∈ vs) (hn : ∀ R, 0 ≤ Y R) (he : edge = Path.toll Y)
    (hz : (D.program (Path.toll Y) a).Rounding z) (p : D.Placement z)
    (ht : ∀ i, Direct (a i) (D.p i) (f i))

include full hn he hz ht

theorem gate_spec (k : Key V n) (h : z (.inr k) ≠ 0) :
    let l := gateWalk vs edge p a k
    Path.Route x (f k.1).zone (p.start k) (p.stop k) l ∧
    charge (Path.toll Y) (p.start k) l ≤ Ledger.allowance p a k ∧
    (k.2 = carrier D z a k.1 → ((f k.1).i :: (f k.1).l).toFinset ⊆ (p.start k :: l).toFinset) ∧
    l.length ≤ lengthCap (Fintype.card V) := by
  obtain ⟨q,r,hq,hr,hu,hv⟩ := Ledger.contacts hz p k h
  have hh := correct full hn he (ht k.1) (Ledger.used (D := D) z k.1) k.2 q r hu hv (by
    intro hk
    apply decide_eq_true
    rwa [← hk])
  unfold gateWalk Ledger.allowance Ledger.credit
  rw [← hq,← hr]
  exact hh

def render (full : ∀ i, i ∈ vs) (hn : ∀ R, 0 ≤ Y R) (he : edge = Path.toll Y)
    (hz : (D.program (Path.toll Y) a).Rounding z) (p : D.Placement z)
    (ht : ∀ i, Direct (a i) (D.p i) (f i)) : Rendering p a :=
  ⟨gateWalk vs edge p a,fun k h => (gate_spec full hn he hz p ht k h).1,
    fun k h => (gate_spec full hn he hz p ht k h).2.1,
    fun k h => (gate_spec full hn he hz p ht k h).2.2.1⟩

theorem render_length (e) (h : z e ≠ 0) :
    ((render full hn he hz p ht).walks e).length ≤ lengthCap (Fintype.card V) := by
  cases e with
  | inl e => exact (wire_length D e).trans (Nat.succ_pos _)
  | inr k => exact (gate_spec full hn he hz p ht k h).2.2.2

theorem render_bound {S : Finset V} (F : Control f S) {k m : ℕ}
    (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ)) :
    let r := render full hn he hz p ht
    (∑ e, ((r.walks e).length : ℚ) * z e) ≤
      (expansionCap (Fintype.card V) m k : ℚ) := by
  intro r
  have len := render_length full hn he hz p ht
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

end ATSP.Runtime.Expand
