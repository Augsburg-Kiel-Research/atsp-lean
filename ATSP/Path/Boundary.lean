/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Split.CoverDual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The fractional circulation at one path component (Appendix I) -/

@[expose] public section
namespace ATSP.Path
open Finset

/-- Labels can have identical locations and the masses need not be uniform. -/
structure Ports (V E : Type*) [Fintype E] where
  loc : E → V
  mass : E → ℚ
  nonneg : ∀ i, 0 ≤ mass i
  unit : ∑ i, mass i = 1

variable {V E F : Type*} [Fintype E] [Fintype F]

theorem Ports.nonempty (P : Ports V E) : Nonempty E := by
  by_contra he
  have : IsEmpty E := not_nonempty_iff.mp he
  have h := P.unit
  simp at h

variable [DecidableEq V]

def Ports.atVertex (P : Ports V E) (i : V) : ℚ :=
  ∑ e, if P.loc e = i then P.mass e else 0

/-- The exterior vertex is `none`. -/
def closed (P : Ports V E) (Q : Ports V F) (x : Amount V) : Amount (Option V)
  | (none, none) => 0
  | (none, some j) => P.atVertex j
  | (some i, none) => Q.atVertex i
  | (some i, some j) => x (i,j)

variable [Fintype V]

theorem Ports.eval (P : Ports V E) (w : V → ℚ) :
    ∑ i, w i * P.atVertex i = ∑ e, P.mass e * w (P.loc e) := by
  simp only [Ports.atVertex,mul_sum]
  rw [sum_comm]
  simp [mul_ite,mul_comm]

theorem closed_price (P : Ports V E) (Q : Ports V F) (x : Amount V)
    (w : Option V → Option V → ℚ) :
    price w (closed P Q x) =
      (∑ e, P.mass e * w none (some (P.loc e))) +
      (∑ f, Q.mass f * w (some (Q.loc f)) none) +
      price (fun i j => w (some i) (some j)) x := by
  simp only [price, Fintype.sum_option, closed, mul_zero, zero_add, sum_add_distrib]
  rw [P.eval (fun i => w none (some i)), Q.eval (fun i => w (some i) none)]
  ac_rfl

/-- Price comparison after subtracting a potential. The hypothesis on
the internal distances only needs to hold on the positive support. -/
theorem closed_bound (P : Ports V E) (Q : Ports V F) (x : Amount V)
    (hx : TourFeasible (closed P Q x))
    (w : Option V → Option V → ℚ) (p : V → ℚ) (c : V → V → ℚ)
    (α : E → ℚ) (β : F → ℚ) (A B : ℚ)
    (hi : ∀ e, w none (some (P.loc e)) ≤ p (P.loc e) + A - α e)
    (ho : ∀ f, w (some (Q.loc f)) none ≤ -p (Q.loc f) + B - β f)
    (hc : ∀ u v, 0 < x (u,v) → w (some u) (some v) ≤ c u v + (p v - p u)) :
    price w (closed P Q x) ≤
      (A - ∑ e, P.mass e * α e) + (B - ∑ f, Q.mass f * β f) + price c x := by
  let ψ : Option V → ℚ := (Option.elim · 0 p)
  let cost (i j : Option V) := w i j - (ψ j - ψ i)
  have he : price cost (closed P Q x) = price w (closed P Q x) := by
    have hz := Cover.potential_sum ψ (closed P Q x)
    simp only [hx.balance,mul_zero,sum_const_zero,neg_zero] at hz
    unfold price at hz ⊢
    simp only [cost,sub_mul,sum_sub_distrib] at hz ⊢
    rw [hz,sub_zero]
  rw [← he, closed_price]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have eq : A - ∑ e, P.mass e * α e = ∑ e, P.mass e * (A - α e) := by
      rw [show (∑ e, P.mass e * (A - α e)) =
        (∑ e, P.mass e) * A - ∑ e, P.mass e * α e by
          simp only [mul_sub,sum_sub_distrib,sum_mul], P.unit, one_mul]
    rw [eq]
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg e)
    change w none (some (P.loc e)) - (p (P.loc e) - 0) ≤ A - α e
    linarith [hi e]
  · have eq : B - ∑ f, Q.mass f * β f = ∑ f, Q.mass f * (B - β f) := by
      rw [show (∑ f, Q.mass f * (B - β f)) =
        (∑ f, Q.mass f) * B - ∑ f, Q.mass f * β f by
          simp only [mul_sub,sum_sub_distrib,sum_mul], Q.unit, one_mul]
    rw [eq]
    refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (Q.nonneg f)
    change w (some (Q.loc f)) none - (0 - p (Q.loc f)) ≤ B - β f
    linarith [ho f]
  · refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    have hn : 0 ≤ x (u,v) := hx.nonneg (some u,some v)
    rcases hn.eq_or_lt with hz|hp
    · simp [← hz]
    exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (hc u v hp)) hp.le

end ATSP.Path
