/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An integer evaluator for signed affine combinations

Coordinates are numbered from one, with coordinate zero fixed at one. To
avoid a scan of all input rows for each coordinate, evaluate the expression
once at powers of a large base. The mass bound prevents carries between
adjacent signed coefficients. No uniqueness of representation is assumed.
-/

@[expose] public section
namespace ATSP.Certificate.Tour

inductive Expr where
  | var (j : ℕ)
  | add (x y : Expr)
  | scale (c : ℤ) (x : Expr)

namespace Expr

instance : Add Expr := ⟨add⟩
instance : SMul ℤ Expr := ⟨scale⟩
instance : Neg Expr := ⟨scale (-1)⟩
instance : Sub Expr := ⟨fun x y => add x (scale (-1) y)⟩
instance : One Expr := ⟨var 0⟩
instance : Zero Expr := ⟨scale 0 (var 0)⟩

def eval (x : ℕ → ℚ) : Expr → ℚ
  | .var j => x j
  | .add u v => u.eval x + v.eval x
  | .scale k u => k * u.eval x

@[simp] theorem eval_add (x : ℕ → ℚ) (u v : Expr) :
    (u+v).eval x = u.eval x + v.eval x := rfl
@[simp] theorem eval_mul (x : ℕ → ℚ) (k : ℤ) (u : Expr) :
    (k • u).eval x = k * u.eval x := rfl
@[simp] theorem eval_zero (x : ℕ → ℚ) : (0 : Expr).eval x = 0 := by
  change ((0:ℤ):ℚ)*x 0 = 0
  simp
@[simp] theorem eval_one (x : ℕ → ℚ) : (1 : Expr).eval x = x 0 := rfl
@[simp] theorem eval_sub (x : ℕ → ℚ) (u v : Expr) :
    (u-v).eval x = u.eval x - v.eval x := by
  change u.eval x + ((-1:ℤ):ℚ) * v.eval x = _
  simp [sub_eq_add_neg]
@[simp] theorem eval_neg (x : ℕ → ℚ) (u : Expr) : (-u).eval x = -u.eval x := by
  change ((-1:ℤ):ℚ) * u.eval x = _
  simp

def coeff (n : ℕ) : Expr → ℤ
  | .var j => if n = j then 1 else 0
  | .add u v => u.coeff n + v.coeff n
  | .scale k u => k * u.coeff n

def mass : Expr → ℤ
  | .var _ => 1
  | .add u v => u.mass + v.mass
  | .scale k u => |k| * u.mass

def top : Expr → ℕ
  | .var j => j
  | .add u v => max u.top v.top
  | .scale _ u => u.top

def pad : ℤ := 2^199
def base : ℤ := 2*pad

def encode (n : ℕ) : Expr → ℤ
  | .var j => if n ≤ j then base^(j-n) else 0
  | .add u v => u.encode n + v.encode n
  | .scale k u => k * u.encode n

def digit (z : ℤ) : ℤ := (z+pad)%base-pad
def rest (z : ℤ) : ℤ := (z+pad)/base

def lower : ℕ → ℤ → ℤ
  | 0, _ => 0
  | d+1, z => min 0 (digit z) + lower d (rest z)

def minimum (u : Expr) (d : ℕ) : ℤ := digit (u.encode 0) + lower d (rest (u.encode 0))

def test (u : Expr) (d : ℕ) : Bool :=
  decide (u.top ≤ d) && decide (u.mass < pad) && decide (0 < u.minimum d)

theorem coeff_abs (u : Expr) (n : ℕ) : |u.coeff n| ≤ u.mass := by
  induction u with
  | var j => by_cases h : n = j <;> simp [coeff,mass,h]
  | add u v hu hv => exact (abs_add_le _ _).trans (add_le_add hu hv)
  | scale k u hu =>
    rw [coeff, mass, abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

theorem encode_step (u : Expr) (n : ℕ) :
    u.encode n = u.coeff n + base * u.encode (n+1) := by
  induction u with
  | var j =>
    rcases lt_trichotomy n j with hl|rfl|hr
    · have h : j-n = j-(n+1)+1 := by omega
      simp only [encode, coeff, hl.le, hl.ne, show n+1 ≤ j from hl, ↓reduceIte,
        h, pow_succ, zero_add]
      exact mul_comm _ _
    · simp [encode,coeff]
    · simp [encode,coeff,show ¬ n ≤ j by omega, show ¬ n+1 ≤ j by omega, hr.ne']
  | add u v hu hv => simp only [encode,coeff,hu,hv]; ring
  | scale k u hu => simp only [encode,coeff,hu]; ring

theorem decode {u : Expr} (hu : u.mass < pad) (n : ℕ) :
    digit (u.encode n) = u.coeff n ∧ rest (u.encode n) = u.encode (n+1) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp ((u.coeff_abs n).trans_lt hu)
  have he : u.encode n + pad = (u.coeff n + pad) + base * u.encode (n+1) := by
    rw [encode_step]
    ring
  have hn : 0 ≤ u.coeff n + pad := by omega
  have hb : u.coeff n + pad < base := by unfold base; omega
  unfold digit rest
  rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hn hb, add_sub_cancel_right,
    Int.add_mul_ediv_left _ _ (by decide +kernel : base ≠ 0), Int.ediv_eq_zero_of_lt hn hb, zero_add]
  exact ⟨rfl,rfl⟩

def tail (x : ℕ → ℚ) (n : ℕ) (u : Expr) := u.eval (fun j => if n ≤ j then x j else 0)

theorem tail_step (u : Expr) (x : ℕ → ℚ) (n : ℕ) :
    u.tail x n = u.coeff n * x n + u.tail x (n+1) := by
  induction u with
  | var j =>
    rcases lt_trichotomy n j with hl|rfl|hr
    · simp [tail,eval,coeff,hl.le,hl.ne, show n+1 ≤ j from hl]
    · simp [tail,eval,coeff]
    · simp [tail,eval,coeff,show ¬ n ≤ j by omega, show ¬ n+1 ≤ j by omega, hr.ne']
  | add u v hu hv =>
    unfold tail at *
    simp only [eval,coeff,hu,hv,Int.cast_add]
    ring
  | scale k u hu =>
    unfold tail at *
    simp only [eval,coeff,hu,Int.cast_mul]
    ring

theorem tail_zero {u : Expr} (x : ℕ → ℚ) {n : ℕ} (ht : u.top < n) :
    u.tail x n = 0 := by
  unfold tail
  induction u with
  | var j => simp [eval,show ¬ n ≤ j from not_le.mpr ht]
  | add u v hu hv =>
    rw [top,max_lt_iff] at ht
    simp [eval,hu ht.1,hv ht.2]
  | scale k u hu => simp [eval,hu ht]

private theorem lower_le {u : Expr} {x : ℕ → ℚ} (hm : u.mass < pad)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (n d : ℕ) (ht : u.top < n+d) :
    (lower d (u.encode n) : ℚ) ≤ u.tail x n := by
  induction d generalizing n with
  | zero => rw [tail_zero x (n := n) ht]; simp [lower]
  | succ d ih =>
    rw [lower,(decode hm n).1,(decode hm n).2,Int.cast_add,tail_step,Int.cast_min,Int.cast_zero]
    refine add_le_add ?_ (ih (n+1) (by omega))
    rcases le_total (0:ℚ) (u.coeff n) with h | h
    · exact (min_le_left _ _).trans (mul_nonneg h (hx n).1)
    · exact (min_le_right _ _).trans (by linarith [mul_le_mul_of_nonpos_left (hx n).2 h])

theorem positive {u : Expr} {d : ℕ} (h : u.test d = true)
    {x : ℕ → ℚ} (h0 : x 0 = 1) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) : 0 < u.eval x := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht,hm⟩,hp⟩ := h
  have he : u.eval x = u.tail x 0 := by simp [tail]
  rw [he,tail_step,h0,mul_one]
  have hh : (0:ℚ) < u.minimum d := by exact_mod_cast hp
  rw [minimum,(decode hm 0).1,(decode hm 0).2,Int.cast_add] at hh
  exact hh.trans_le (add_le_add le_rfl (lower_le hm hx 1 d (by omega)))

end Expr
end ATSP.Certificate.Tour
