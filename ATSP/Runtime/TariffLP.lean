/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Penalty
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matrix form of the compact pricing problem

Heights and crossings have explicit nonnegativity rows. Potentials are
free. The rows for an absent support arc or a vertex outside the anchor
set are zero. Thus both index types depend only on the vertex type.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Prices.Compact.TariffLP
open Matrix Finset

abbrev Pair (V : Type*) := V × V
abbrev Triple (V : Type*) := (V × V) × V
abbrev Col (V : Type*) := Pair V ⊕ Triple V ⊕ V
abbrev Row (V : Type*) := Pair V ⊕ Pair V ⊕ Pair V ⊕ Triple V ⊕ Triple V ⊕ Pair V ⊕ Unit

variable {V : Type*}

def height (t v : V) : Col V := .inl (v,t)
def cross (t : V) (e : V × V) : Col V := .inr (.inl (e,t))
def potential (v : V) : Col V := .inr (.inr v)

def unpack (z : Col V → ℚ) : Point V where
  height t v := z (height t v)
  cross t e := z (cross t e)
  π v := z (potential v)

def encode (p : Point V) : Col V → ℚ :=
  Sum.elim (fun a => p.height a.2 a.1) (Sum.elim (fun a => p.cross a.2 a.1) p.π)

theorem unpack_encode (p : Point V) : unpack (encode p) = p := rfl

theorem encode_unpack (z : Col V → ℚ) : encode (unpack z) = z := by
  funext j
  rcases j with h|w|v <;> rfl

variable [DecidableEq V]

def support (x : Amount V) (e : V × V) : Col V → ℚ :=
  if 0 < x e then
    Sum.elim 0 (Sum.elim (fun a => if e = a.1 then 1 else 0) (incidence e))
  else 0

def budget (b : V → ℚ) : Col V → ℚ :=
  -(Sum.elim (fun a => if a.1 = a.2 then 1 else 0) (Sum.elim 0 b))

def matrix (B : Finset V) (b : V → ℚ) (x : Amount V) : Matrix (Row V) (Col V) ℚ :=
  Matrix.of <| Sum.elim (fun a => -Pi.single (height a.2 a.1) 1) <|
    Sum.elim (fun a => Pi.single (height a.2 a.1) 1 - Pi.single (height a.2 a.2) 1) <|
    Sum.elim (fun a => if a.1 ∈ B then Pi.single (height a.2 a.1) 1 else 0) <|
    Sum.elim (fun a => -Pi.single (cross a.2 a.1) 1) <|
    Sum.elim (fun a => Pi.single (height a.2 a.1.2) 1 - Pi.single (height a.2 a.1.1) 1 -
      Pi.single (cross a.2 a.1) 1) <|
    Sum.elim (support x) (fun _ => budget b)

variable [Fintype V]

def rhs (c x : Amount V) : Row V → ℚ :=
  Sum.elim 0 <| Sum.elim 0 <| Sum.elim 0 <| Sum.elim 0 <| Sum.elim 0 <|
    Sum.elim (fun e => if 0 < x e then c e else 0) (fun _ => -(c ⬝ᵥ x))

def objective (V : Type*) [Fintype V] : Col V → ℚ :=
  -(Sum.elim (fun _ => (Fintype.card V : ℚ) + 1) (Sum.elim (fun _ => 1) 0))

omit [DecidableEq V] in
theorem eval_objective (z : Col V → ℚ) : objective V ⬝ᵥ z = -fee (unpack z) := by
  rw [objective,neg_dotProduct]
  simp [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,fee,unpack,
    height,cross,mul_sum,Pair,Triple]

theorem eval_budget (b : V → ℚ) (z : Col V → ℚ) :
    budget b ⬝ᵥ z = -((∑ t, (unpack z).height t t) + ∑ v, b v * (unpack z).π v) := by
  rw [budget,neg_dotProduct]
  simp [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,unpack,height,potential,Pair,Triple]

theorem eval_support (x : Amount V) (z : Col V → ℚ) (e : V × V) :
    support x e ⬝ᵥ z =
      if 0 < x e then (∑ t, (unpack z).cross t e) +
        ((unpack z).π e.1 - (unpack z).π e.2) else 0 := by
  unfold support
  split
  · simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
      zero_mul,sum_const_zero,zero_add,incidence,sub_mul,sum_sub_distrib]
    rw [Fintype.sum_prod_type]
    simp [unpack,cross,potential]
  · rw [zero_dotProduct]

def values (B : Finset V) (b : V → ℚ) (x : Amount V) (p : Point V) : Row V → ℚ :=
  Sum.elim (fun a => -p.height a.2 a.1) <|
  Sum.elim (fun a => p.height a.2 a.1 - p.height a.2 a.2) <|
  Sum.elim (fun a => if a.1 ∈ B then p.height a.2 a.1 else 0) <|
  Sum.elim (fun a => -p.cross a.2 a.1) <|
  Sum.elim (fun a => p.height a.2 a.1.2 - p.height a.2 a.1.1 - p.cross a.2 a.1) <|
  Sum.elim (fun e => if 0 < x e then (∑ t, p.cross t e) + (p.π e.1 - p.π e.2) else 0)
    (fun _ => -((∑ t, p.height t t) + ∑ v, b v * p.π v))

theorem eval_matrix (B : Finset V) (b : V → ℚ) (x : Amount V) (z : Col V → ℚ) :
    matrix B b x *ᵥ z = values B b x (unpack z) := by
  funext r
  rcases r with a|a|a|a|a|e|u <;>
    simp only [matrix,mulVec,of_apply,values,Sum.elim_inl,Sum.elim_inr,neg_dotProduct,
      sub_dotProduct,single_dotProduct,one_mul,eval_support,eval_budget]
  · rfl
  · rfl
  · split
    · rw [single_dotProduct,one_mul]; rfl
    · rw [zero_dotProduct]
  · rfl
  · rfl

theorem values_le (B : Finset V) (b : V → ℚ) (c x : Amount V) (p : Point V) :
    values B b x p ≤ rhs c x ↔ Fits B b c x p := by
  constructor
  · intro h
    have hn (t v) : 0 ≤ p.height t v :=
      neg_nonpos.mp (h (.inl (v,t)))
    refine ⟨hn,fun t v => sub_nonpos.mp (h (.inr (.inl (v,t)))),?_,
      fun t e => neg_nonpos.mp (h (.inr (.inr (.inr (.inl (e,t)))))),
      fun t e => sub_nonpos.mp (h (.inr (.inr (.inr (.inr (.inl (e,t))))))),?_,
      neg_le_neg_iff.mp (h (.inr (.inr (.inr (.inr (.inr (.inr ())))))))⟩
    · intro t v hv
      apply le_antisymm _ (hn t v)
      simpa only [values,rhs,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,ite_eq_left hv] using
        h (.inr (.inr (.inl (v,t))))
    · intro e he
      simpa only [values,rhs,Sum.elim_inl,Sum.elim_inr,ite_eq_left he] using
        h (.inr (.inr (.inr (.inr (.inr (.inl e))))))
  · intro h r
    rcases r with ⟨v,t⟩|⟨v,t⟩|⟨v,t⟩|⟨e,t⟩|⟨e,t⟩|e|u <;>
      simp only [values,rhs,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply]
    · exact neg_nonpos.mpr (h.nn t v)
    · exact sub_nonpos.mpr (h.top t v)
    · split
      · exact (h.zero t v ‹_›).le
      · exact le_rfl
    · exact neg_nonpos.mpr (h.pos t e)
    · exact sub_nonpos.mpr (h.up t e)
    · split
      · exact h.arc e ‹_›
      · exact le_rfl
    · exact neg_le_neg h.opt

theorem feasible (B : Finset V) (b : V → ℚ) (c x : Amount V) (z : Col V → ℚ) :
    matrix B b x *ᵥ z ≤ rhs c x ↔ Fits B b c x (unpack z) := by
  rw [eval_matrix,values_le]

theorem feasible_encode (B : Finset V) (b : V → ℚ) (c x : Amount V) (p : Point V) :
    matrix B b x *ᵥ encode p ≤ rhs c x ↔ Fits B b c x p :=
  feasible B b c x (encode p)

theorem projection (B : Finset V) (b : V → ℚ) (c x : Amount V) (r : ℚ) :
    (∃ z, matrix B b x *ᵥ z ≤ rhs c x ∧ objective V ⬝ᵥ z = r) ↔
      ∃ p, Fits B b c x p ∧ -fee p = r := by
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨_,(feasible _ _ _ _ _).mp hz,(eval_objective _).symm.trans he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨_,(feasible_encode _ _ _ _ _).mpr hp,(eval_objective _).trans he⟩

end ATSP.Prices.Compact.TariffLP
