/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowBalance
public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Subdividing every labelled arc through its own vertex -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.Lean.MaxFlow

variable [DecidableEq U]

/-- The two halves may carry different values before enforcing conservation. -/
def subdivide (x y : E → ℕ) : U ⊕ E → U ⊕ E → ℕ
  | .inl u, .inr e => if (C.edge e).1 = u then x e else 0
  | .inr e, .inl u => if (C.edge e).2 = u then y e else 0
  | _, _ => 0

def matrix : CostNetwork (U ⊕ E) ℤ where
  cap := subdivide C (capacity C) (capacity C)
  cost
    | .inl _, .inr e => cost C e
    | _, _ => 0
  balance := Sum.elim (supply C) (fun _ => 0)

def front (w : U ⊕ E → U ⊕ E → ℕ) (e : E) := w (.inl (C.edge e).1) (.inr e)
def back (w : U ⊕ E → U ⊕ E → ℕ) (e : E) := w (.inr e) (.inl (C.edge e).2)

theorem read_front (x y : E → ℕ) :
    front C (subdivide C x y) = x := by
  funext e
  simp [front,subdivide]

theorem sub_bound {y : E → ℕ} (h : ∀ e, y e ≤ capacity C e) (u v : U ⊕ E) :
    subdivide C y y u v ≤ (matrix C).cap u v := by
  cases u <;> cases v <;> simp only [matrix,subdivide] <;> first | exact le_rfl | split <;> simp [h]

variable [Fintype U]

def netMatrix (w : U ⊕ E → U ⊕ E → ℕ) (v : U ⊕ E) :=
  (∑ u, (w v u:ℤ)) - ∑ u, (w u v:ℤ)

theorem real_net (x : E → ℕ) (u : U) :
    netMatrix (subdivide C x x) (.inl u) = netAt C (fun e => (x e:ℤ)) u := by
  simp [netMatrix,netAt,Fintype.sum_sum_type,subdivide]

theorem dummy_net (x y : E → ℕ) (e : E) :
    netMatrix (subdivide C x y) (.inr e) = (y e:ℤ)-x e := by
  simp [netMatrix,Fintype.sum_sum_type,subdivide]

theorem matrix_form (w : (matrix C).Flow) :
    w.toFun = subdivide C (front C w.toFun) (back C w.toFun) := by
  funext u v
  have hh := w.le_cap u v
  cases u with
  | inl u =>
    cases v with
    | inl v => exact Nat.eq_zero_of_le_zero hh
    | inr e =>
      by_cases he : (C.edge e).1 = u
      · subst u; simp [subdivide,front]
      · simp [matrix,subdivide,he] at hh
        simpa [subdivide,he] using hh
  | inr e =>
    cases v with
    | inr d => exact Nat.eq_zero_of_le_zero hh
    | inl v =>
      by_cases he : (C.edge e).2 = v
      · subst v; simp [subdivide,back]
      · simp [matrix,subdivide,he] at hh
        simpa [subdivide,he] using hh

theorem halves_equal (w : (matrix C).Flow) : back C w.toFun = front C w.toFun := by
  funext e
  have he : netMatrix w.toFun (.inr e) = 0 := w.balance_eq (.inr e)
  rw [matrix_form C w,dummy_net,sub_eq_zero] at he
  exact_mod_cast he

theorem matrix_eq (w : (matrix C).Flow) :
    w.toFun = subdivide C (front C w.toFun) (front C w.toFun) :=
  (matrix_form C w).trans (congrArg (subdivide C (front C w.toFun)) (halves_equal C w))

def encode {y : E → ℕ} (h : C.Rounding (lift C y)) : (matrix C).Flow where
  toFun := subdivide C y y
  le_cap := sub_bound C ((residual_iff C y).mp h).1
  balance_eq v := by
    change netMatrix _ v = _
    cases v with
    | inl u => rw [real_net]; exact ((residual_iff C y).mp h).2 u
    | inr e => rw [dummy_net,sub_self]; rfl

theorem decode (w : (matrix C).Flow) : C.Rounding (lift C (front C w.toFun)) := by
  rw [residual_iff]
  constructor
  · intro e
    have hh := w.le_cap (.inl (C.edge e).1) (.inr e)
    simpa [matrix,subdivide,front] using hh
  · intro u
    have hh : netMatrix w.toFun (.inl u) = supply C u := w.balance_eq (.inl u)
    rwa [matrix_eq C w,real_net] at hh

end ATSP.Runtime.Flow
