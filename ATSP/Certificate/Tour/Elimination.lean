/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Check
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eliminating prices by the rows of Appendix D.1 -/

@[expose] public section
namespace ATSP.Certificate.Tour

variable {R : Type*} [Fintype R]

/-- Variables used by a forward pivot. The reversed application swaps the two sides. -/
structure Arms where
  a : ℚ
  b : ℚ
  F : ℚ
  J : ℚ
  C : ℚ
  xi : ℚ

def Term.bound (v : Term) (d : Arms) : ℚ :=
  match v.kind with
  | .full => d.F
  | .half => d.C
  | .third => d.C + (1 - 1/v.param) * (d.C - d.F)

def Term.offset (v : Term) (d : Arms) : ℚ :=
  -K*d.a - d.xi - K*v.param*(v.bound d)

def Pivot.fixed (w : Pivot) (d : Arms) : ℚ :=
  w.u*(1-d.a-d.F) + w.v*(1-d.b-d.J) + w.i*(1-d.b) + w.j*(1-d.a) +
  w.pq*(-K-d.xi) + w.pi*(-K-d.xi) + w.jq*(-K-d.xi) + w.ji*(-K-d.xi)

/-- The pivot row on the surviving coordinates, in the normalization of D.1. -/
def Pivot.affine (w : Pivot) (d : Arms) : ℚ :=
  (w.fixed d + (w.terms.map fun v => (v.weight:ℚ)*v.offset d).sum) / 10^9

def Holds (y : R → ℚ) (b : ℚ) (c : R → ℚ) : Prop :=
  b + ∑ r, y r * c r ≤ 0

namespace Holds

theorem add {y : R → ℚ} {b b' : ℚ} {c c' : R → ℚ}
    (h : Holds y b c) (h' : Holds y b' c') :
    Holds y (b+b') (fun r => c r + c' r) := by
  unfold Holds at *
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

theorem scale (n : ℕ) {y : R → ℚ} {b : ℚ} {c : R → ℚ} (h : Holds y b c) :
    Holds y (n*b) (fun r => n * c r) := by
  unfold Holds at *
  have eq (r : R) : y r * ((n:ℚ)*c r) = n*(y r*c r) := mul_left_comm _ _ _
  simp only [eq, ← Finset.mul_sum, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h

end Holds

/-- All the (14)–(16) assumptions must be valid at one common price vector. -/
structure Hypotheses (y p q : R → ℚ) (i j : R → ℤ) (d : Arms) : Prop where
  y0 : ∀ r, 0 ≤ y r
  p0 : ∀ r, 0 ≤ p r
  q0 : ∀ r, 0 ≤ q r
  simplex : ∀ r, p r + q r ≤ 1
  i01 : ∀ r, i r = 0 ∨ i r = 1
  j01 : ∀ r, j r = 0 ∨ j r = 1
  U : Holds y (1-d.a-d.F) (fun r => -p r)
  V : Holds y (1-d.b-d.J) (fun r => -q r)
  I : Holds y (1-d.b) (fun r => -(i r:ℚ))
  J : Holds y (1-d.a) (fun r => -(j r:ℚ))
  pq : Holds y (-K-d.xi) (fun r => overlap (p r) (q r))
  pi : Holds y (-K-d.xi) (fun r => overlap (p r) (i r))
  jq : Holds y (-K-d.xi) (fun r => overlap (j r) (q r))
  ji : Holds y (-K-d.xi) (fun r => overlap (j r) (i r))
  interval : ∀ v : Term, 1 ≤ v.param →
    Holds y (v.offset d) (fun r => v.column (q r) (i r))

namespace Pivot

variable {y p q : R → ℚ} {i j : R → ℤ} {d : Arms}

private theorem fixed_holds (w : Pivot) (h : Hypotheses y p q i j d) :
    Holds y (w.fixed d) (fun r => w.basic (p r) (q r) (i r) (j r)) := by
  have ha := (h.U.scale w.u).add (h.V.scale w.v)
  have hb := (ha.add (h.I.scale w.i)).add (h.J.scale w.j)
  have hc := (hb.add (h.pq.scale w.pq)).add (h.pi.scale w.pi)
  have he := (hc.add (h.jq.scale w.jq)).add (h.ji.scale w.ji)
  unfold Holds at he ⊢
  refine le_trans (le_of_eq ?_) he
  unfold fixed
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold basic
  ring

private theorem estimates_hold (vs : List Term) (h : Hypotheses y p q i j d)
    (hv : vs.all Term.valid = true) :
    Holds y (vs.map fun v => (v.weight:ℚ)*v.offset d).sum
      (fun r => (vs.map fun v => (v.weight:ℚ)*v.column (q r) (i r)).sum) := by
  induction vs with
  | nil => simp [Holds]
  | cons v vs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    simp only [List.map_cons, List.sum_cons]
    exact ((h.interval v (Term.valid_param hv.1)).scale v.weight).add (ih hv.2)

/-- The individual prices disappear, leaving an inequality valid at this pivot. -/
theorem eliminate {w : Pivot} {cuts : List ℕ} (ht : w.check cuts = true)
    (h : Hypotheses y p q i j d) : w.affine d ≤ 0 := by
  have hv := (Bool.and_eq_true_iff.mp ht).1
  have hb := (w.fixed_holds h).add (estimates_hold w.terms h hv)
  have hp : 0 ≤ ∑ r, y r * w.price (p r) (q r) (i r) (j r) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (h.y0 r)
      (price_nonneg ht (h.p0 r) (h.q0 r) (h.simplex r) (h.i01 r) (h.j01 r))
  unfold affine
  apply div_nonpos_of_nonpos_of_nonneg _ (by decide +kernel)
  exact (le_add_of_nonneg_right hp).trans hb

end Pivot
end ATSP.Certificate.Tour
