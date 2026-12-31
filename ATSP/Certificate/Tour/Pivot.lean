/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Price coefficients in Proposition 2

The parameter of a row from (16) is 500/t. The coordinate q stays unscaled
in the proof. Segment endpoints are stored in thousandths. Each polynomial
has integral coefficients after multiplication by 400 times a common multiple
of all t. This permits exact reduction by the Lean kernel.
-/

@[expose] public section
namespace ATSP.Certificate.Tour

def B : ℚ := 717/200
def K : ℚ := 517/200

/-- This common multiple is verified on every term. -/
def common : ℕ := 535422888000

inductive Estimate where
  | full | half | third

/-- A row of (16), including the choice of bound from Lemma 7. -/
structure Term where
  useI : Bool
  kind : Estimate
  t : ℕ
  weight : ℕ

/-- The eight initial weights follow (14) and (15) in order. -/
structure Pivot where
  u : ℕ
  v : ℕ
  i : ℕ
  j : ℕ
  pq : ℕ
  pi : ℕ
  jq : ℕ
  ji : ℕ
  terms : List Term

structure Polynomial where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Polynomial

def eval (p : Polynomial) (q : ℚ) : ℚ := p.a*q^2 + p.b*q + p.c

def add (p s : Polynomial) : Polynomial := ⟨p.a+s.a, p.b+s.b, p.c+s.c⟩

theorem eval_add (p s : Polynomial) (q : ℚ) :
    (add p s).eval q = p.eval q + s.eval q := by
  simp only [add, eval, Int.cast_add]
  ring

def value (p : Polynomial) (t : ℤ) : ℤ := (p.a*t + 1000*p.b)*t + 1000000*p.c

/-- Clear all endpoint denominators before invoking the decision procedure. -/
def test (p : Polynomial) (l r : ℕ) : Bool :=
  decide (0 ≤ p.value l) && decide (0 ≤ p.value r) &&
    (!(decide (0 < p.a) && decide (2*p.a*l < -1000*p.b) &&
      decide (-1000*p.b < 2*p.a*r)) || decide (p.b*p.b ≤ 4*p.a*p.c))

private theorem endpoint {p : Polynomial} {l : ℕ} (h : 0 ≤ p.value l) :
    0 ≤ p.eval ((l:ℚ)/1000) := by
  unfold value at h
  have hh : (0:ℚ) ≤ (p.a*(l:ℚ) + 1000*p.b)*l + 1000000*p.c := by exact_mod_cast h
  unfold eval
  linarith

theorem sound {p : Polynomial} {l r : ℕ} {q : ℚ}
    (h : p.test l r = true) (lo : l ≤ 1000*q) (hi : 1000*q ≤ r) : 0 ≤ p.eval q := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  apply segmentTest.nonneg (l := (l:ℚ)/1000) (r := (r:ℚ)/1000)
    (a := (p.a:ℚ)) (b := (p.b:ℚ)) (c := (p.c:ℚ)) _ (by linarith) (by linarith)
  refine ⟨endpoint h.1.1, endpoint h.1.2, ?_⟩
  intro ha hl hr
  have h1 : 0 < p.a := by exact_mod_cast ha
  have h2 : 2*p.a*l < -1000*p.b := by
    exact_mod_cast (show 2*(p.a:ℚ)*l < -1000*p.b by linarith)
  have h3 : -1000*p.b < 2*p.a*r := by
    exact_mod_cast (show -1000*(p.b:ℚ) < 2*(p.a:ℚ)*r by linarith)
  rcases h.2 with bad | good
  · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3] at bad
    contradiction
  · rw [pow_two]
    exact_mod_cast good

end Polynomial

namespace Term

def param (v : Term) : ℚ := 500 / v.t

def column (v : Term) (q i : ℚ) : ℚ :=
  (if v.useI then i else q) * (B * min (1/2) (v.param*q) - 1)

def valid (v : Term) : Bool :=
  decide (0 < v.t) && decide (v.t ≤ 500) && decide (common/v.t * v.t = common)

def whole (v : Term) (l r : ℕ) : Bool := decide (v.t ≤ l) || decide (r ≤ v.t)

def poly (v : Term) (i : ℤ) (l : ℕ) : Polynomial :=
  let w : ℤ := v.weight
  let d : ℤ := common
  if v.t ≤ l then
    if v.useI then ⟨0,0,i*w*317*d⟩ else ⟨0,w*317*d,0⟩
  else
    let k : ℤ := (common/v.t : ℕ)
    if v.useI then ⟨0,i*w*717000*k,-i*w*400*d⟩ else ⟨w*717000*k,-w*400*d,0⟩

theorem valid_param {v : Term} (hv : v.valid = true) : 1 ≤ v.param := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rw [param, le_div_iff₀ (by exact_mod_cast hv.1.1 : (0:ℚ) < v.t), one_mul]
  exact_mod_cast hv.1.2

theorem poly_eval {v : Term} {l r : ℕ} (hv : v.valid = true) (hw : v.whole l r = true)
    (i : ℤ) {q : ℚ} (lo : l ≤ 1000*q) (hi : 1000*q ≤ r) :
    (v.poly i l).eval q = (400*common:ℚ) * (v.weight * v.column q i) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [whole, Bool.or_eq_true, decide_eq_true_eq] at hw
  have ht : (0:ℚ) < v.t := by exact_mod_cast hv.1.1
  by_cases h : v.t ≤ l
  · have hh : (1:ℚ)/2 ≤ v.param*q := by
      rw [param, div_mul_eq_mul_div, le_div_iff₀ ht]
      linarith only [lo, (show (v.t:ℚ) ≤ l by exact_mod_cast h)]
    cases hu : v.useI <;>
      simp only [poly, h, ↓reduceIte, hu, Bool.false_eq_true, Polynomial.eval, column,
        min_eq_left hh, B, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero] <;> ring
  · have hr : r ≤ v.t := hw.resolve_left h
    have hh : v.param*q ≤ (1:ℚ)/2 := by
      rw [param, div_mul_eq_mul_div, div_le_iff₀ ht]
      linarith only [hi, (show (r:ℚ) ≤ v.t by exact_mod_cast hr)]
    have hk : (common:ℚ) / v.t = ((common / v.t : ℕ) : ℚ) := by
      rw [div_eq_iff ht.ne']
      exact_mod_cast hv.2.symm
    cases hu : v.useI <;>
      simp only [poly, h, ↓reduceIte, hu, Bool.false_eq_true, Polynomial.eval, column,
        min_eq_right hh, B, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_zero,
        Int.cast_neg] <;> rw [← hk, param] <;> ring

end Term

end ATSP.Certificate.Tour
