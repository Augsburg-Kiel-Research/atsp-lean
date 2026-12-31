/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactFlow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Equality form for the three cut programs

The nonnegative variables are the original amounts, the capacities
under test, one flow per target, its unused capacities and its surplus
receipts. Outside the tested block a receipt row only fixes a dummy
surplus to zero. A fixed coordinate can encode either a missing arc
or a prescribed boundary value.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Matrix

abbrev Arc (V : Type*) := V × V
abbrev Row (V : Type*) := V ⊕ Arc V ⊕ Arc V ⊕ (V × Arc V) ⊕ (V × V)
abbrev Col (V : Type*) := Arc V ⊕ Arc V ⊕ (V × Arc V) ⊕ (V × Arc V) ⊕ (V × V)

structure Input (V : Type*) where
  block : Finset V
  demand : ℚ
  balance : V → ℚ
  lock : Arc V → Bool
  fixed : Amount V
  complement : Bool
  offset : Amount V

variable {V : Type*}

def arc (e : Arc V) : Col V := .inl e
def cap (e : Arc V) : Col V := .inr (.inl e)
def flow (t : V) (e : Arc V) : Col V := .inr (.inr (.inl (t,e)))
def spare (t : V) (e : Arc V) : Col V := .inr (.inr (.inr (.inl (t,e))))
def surplus (t i : V) : Col V := .inr (.inr (.inr (.inr (t,i))))

def project (z : Col V → ℚ) : Amount V := z ∘ arc

namespace Input
variable (p : Input V)

def sign : ℚ := if p.complement then 1 else -1

def capacity (y : Amount V) : Amount V := fun e => p.offset e - p.sign * y e

variable [DecidableEq V]

def required (t i : V) : ℚ :=
  if i ∈ p.block then (if i = t then p.demand else 0) else 0

def rhs : Row V → ℚ :=
  Sum.elim p.balance <| Sum.elim (fun e => if p.lock e then p.fixed e else 0) <|
  Sum.elim p.offset <| Sum.elim 0 (fun a => p.required a.1 a.2)

variable [Fintype V]

def flux (idx : Arc V → Col V) (i : V) : Col V → ℚ :=
  ∑ e, Pi.single (idx e) (Prices.incidence e i)

def receipt (t i : V) : Col V → ℚ :=
  if i ∈ p.block then -flux (flow t) i else 0

def matrix : Matrix (Row V) (Col V) ℚ :=
  Matrix.of <| Sum.elim (flux arc) <|
    Sum.elim (fun e => if p.lock e then Pi.single (arc e) 1 else 0) <|
    Sum.elim (fun e => Pi.single (cap e) 1 + Pi.single (arc e) p.sign) <|
    Sum.elim (fun a => Pi.single (flow a.1 a.2) 1 + Pi.single (spare a.1 a.2) 1 -
      Pi.single (cap a.2) 1) (fun a => p.receipt a.1 a.2 - Pi.single (surplus a.1 a.2) 1)

def Feasible (z : Col V → ℚ) : Prop := 0 ≤ z ∧ p.matrix *ᵥ z = p.rhs

theorem eval_flux (idx : Arc V → Col V) (z : Col V → ℚ) (i : V) :
    flux idx i ⬝ᵥ z = div (z ∘ idx) i := by
  rw [flux,sum_dotProduct,← Prices.div_eq]
  exact sum_congr rfl fun e _ => (single_dotProduct z _ _).trans (mul_comm _ _)

theorem eval_receipt (z : Col V → ℚ) (t i : V) :
    p.receipt t i ⬝ᵥ z = if i ∈ p.block then -div (z ∘ flow t) i else 0 := by
  unfold receipt
  split
  · rw [neg_dotProduct,eval_flux]
  · rw [zero_dotProduct]

theorem equations (z : Col V → ℚ) :
    p.matrix *ᵥ z = p.rhs ↔
      (∀ i, div (project z) i = p.balance i) ∧
      (∀ e, p.lock e → project z e = p.fixed e) ∧
      (∀ e, z (cap e) = p.capacity (project z) e) ∧
      (∀ t e, z (spare t e) = z (cap e) - z (flow t e)) ∧
      (∀ t i, z (surplus t i) =
        if i ∈ p.block then -div (z ∘ flow t) i - (if i = t then p.demand else 0) else 0) := by
  have bal (i : V) : (p.matrix *ᵥ z) (.inl i) = div (project z) i := eval_flux _ _ _
  have lock (e : Arc V) : (p.matrix *ᵥ z) (.inr (.inl e)) =
      if p.lock e then project z e else 0 := by
    change (if p.lock e then Pi.single (arc e) (1:ℚ) else 0) ⬝ᵥ z = _
    split
    · rw [single_dotProduct,one_mul]; rfl
    · rw [zero_dotProduct]
  have bounded (e : Arc V) : (p.matrix *ᵥ z) (.inr (.inr (.inl e))) =
      z (cap e) + p.sign * project z e := by
    change (Pi.single (cap e) (1:ℚ) + Pi.single (arc e) p.sign) ⬝ᵥ z = _
    rw [add_dotProduct,single_dotProduct,single_dotProduct,one_mul]
    rfl
  have free (t : V) (e : Arc V) : (p.matrix *ᵥ z) (.inr (.inr (.inr (.inl (t,e))))) =
      z (flow t e) + z (spare t e) - z (cap e) := by
    change (Pi.single (flow t e) (1:ℚ) + Pi.single (spare t e) 1 -
      Pi.single (cap e) 1) ⬝ᵥ z = _
    simp only [sub_dotProduct,add_dotProduct,single_dotProduct,one_mul]
  have received (t i : V) : (p.matrix *ᵥ z) (.inr (.inr (.inr (.inr (t,i))))) =
      (if i ∈ p.block then -div (z ∘ flow t) i else 0) - z (surplus t i) := by
    change (p.receipt t i - Pi.single (surplus t i) 1) ⬝ᵥ z = _
    rw [sub_dotProduct,eval_receipt,single_dotProduct,one_mul]
  constructor
  · intro eq
    refine ⟨fun i => (bal i).symm.trans (congrFun eq _),fun e hl => ?_,
      fun e => ?_,fun t e => ?_,fun t i => ?_⟩
    · have h := (lock e).symm.trans (congrFun eq _)
      simpa [rhs,hl] using h
    · exact eq_sub_iff_add_eq.mpr ((bounded e).symm.trans (congrFun eq _))
    · have h : z (flow t e) + z (spare t e) - z (cap e) = 0 :=
        (free t e).symm.trans (congrFun eq _)
      rw [eq_sub_iff_add_eq,add_comm]
      exact sub_eq_zero.mp h
    · have h : (if i ∈ p.block then -div (z ∘ flow t) i else 0) - z (surplus t i) =
          p.required t i := (received t i).symm.trans (congrFun eq _)
      by_cases hi : i ∈ p.block
      · rw [required,ite_eq_left hi,ite_eq_left hi] at h
        rw [ite_eq_left hi]
        linarith only [h]
      · simp [required,hi] at h
        rw [ite_eq_right hi]
        exact h
  · rintro ⟨a,b,c,d,e⟩
    funext r
    rcases r with i|u|u|⟨t,u⟩|⟨t,i⟩
    · rw [bal,a]; rfl
    · rw [lock]
      by_cases hl : p.lock u <;> simp [rhs,hl,b]
    · rw [bounded,c,capacity,sub_add_cancel]; rfl
    · rw [free,d,add_sub_cancel,sub_self]; rfl
    · rw [received,e]
      change _ = p.required t i
      by_cases hi : i ∈ p.block <;> simp [required,hi]

end Input

theorem size (V : Type*) [Fintype V] :
    Fintype.card (Row V) = Fintype.card V ^ 3 + 3 * Fintype.card V ^ 2 + Fintype.card V ∧
    Fintype.card (Col V) = 2 * Fintype.card V ^ 3 + 3 * Fintype.card V ^ 2 := by
  simp only [Row,Col,Arc,Fintype.card_sum,Fintype.card_prod]
  constructor <;> ring

end ATSP.Runtime.Compact
