/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Table
public import ATSP.Certificate.Tour.Elimination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The integer pivot row agrees with the rational elimination theorem -/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

def readArms (E : ℤ) (a b F J P H : Expr) (z : ℕ → ℚ) : Arms :=
  ⟨a.eval z,b.eval z,F.eval z,J.eval z,P.eval z/2+(E:ℚ)/U*H.eval z,xi.eval z⟩

private theorem scaleBound_correct {v : Term} (hv : v.valid = true)
    (E : ℤ) (a b F J P H : Expr) (z : ℕ → ℚ) :
    (scaledBound v F (U • P + (2*E) • H)).eval z =
      2*(U:ℚ)*M * (v.param * v.bound (readArms E a b F J P H z)) := by
  have hp := Term.valid_param hv
  have hc : v.param * (1-1/v.param) = v.param-1 := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ (by linarith : v.param ≠ 0)]
  simp only [Term.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  have ht : (0:ℚ) < v.t := by exact_mod_cast hv.1.1
  have hk : (common:ℚ) / v.t = ((common / v.t : ℕ) : ℚ) := by
    rw [div_eq_iff ht.ne']
    exact_mod_cast hv.2.symm
  cases h : v.kind <;>
    simp only [scaledBound,h,Term.bound,Expr.eval_sub,Expr.eval_mul,Expr.eval_add,Int.cast_mul,
      Int.cast_sub,Int.cast_ofNat,Int.cast_natCast, readArms]
  all_goals
    try rw [mul_add v.param, ← mul_assoc v.param, hc]
    simp only [U,M,Scales.unit,Term.param, Int.cast_natCast, Nat.cast_ofNat, ← hk]
    ring

private def sumTerms (E : ℤ) (a F P H : Expr) (terms : List Term) : Expr :=
  terms.foldr (fun v acc => (v.weight:ℤ) • ((1034*U*M) • a + (400*U*M) • xi +
    (517:ℤ) • (scaledBound v F (U • P + (2*E) • H))) + acc) 0

set_option maxHeartbeats 600000 in
private theorem sumTerms_correct (E : ℤ) (a b F J P H : Expr) (z : ℕ → ℚ)
    (vs : List Term) (hv : vs.all Term.valid = true) :
    (sumTerms E a F P H vs).eval z =
      -400*(U:ℚ)*M * (vs.map fun v => (v.weight:ℚ)*v.offset (readArms E a b F J P H z)).sum := by
  induction vs with
  | nil => simp [sumTerms]
  | cons v vs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    have hc := scaleBound_correct hv.1 E a b F J P H z
    unfold sumTerms at *
    simp only [List.foldr_cons, List.map_cons,List.sum_cons,Expr.eval_add,Expr.eval_mul,
      Int.cast_natCast,Int.cast_mul,Int.cast_ofNat, ih hv.2,hc,Term.offset,K,readArms]
    ring

set_option maxHeartbeats 1200000 in
theorem pivotPart_correct (w : CheckedPivot) (E : ℤ) (a b F J P H : Expr)
    {z : ℕ → ℚ} (hz : z 0 = 1) :
    (pivotPart E a b F J P H w.row).eval z =
      400*(U:ℚ)*M*1000000000 * w.row.affine (readArms E a b F J P H z) := by
  have hs := sumTerms_correct E a b F J P H z w.row.terms
    (Bool.and_eq_true_iff.mp w.verified).1
  unfold sumTerms at hs
  unfold pivotPart
  rw [Expr.eval_sub,hs]
  simp only [Expr.eval_add,Expr.eval_mul,Expr.eval_sub,Expr.eval_one,hz,
    Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_add,
    Pivot.affine,Pivot.fixed,K,readArms]
  ring

def pivotInput (s : Case) (z : ℕ → ℚ) (v : Location) (rev : Bool) : Arms :=
  if rev then readArms s.row.e v.b v.a v.J v.F v.Q v.G z
  else readArms s.row.e v.a v.b v.F v.J v.P v.H z

theorem pivot_correct (s : Case) (v : Location) (rev : Bool) (w : CheckedPivot)
    {z : ℕ → ℚ} (hz : z 0 = 1) :
    (expression s (.pivot v rev w)).eval z =
      (denominator s.row:ℚ) * w.row.affine (pivotInput s z v rev) := by
  cases rev <;>
    simp only [expression, Bool.false_eq_true, ↓reduceIte, Expr.eval_mul, pivotPart_correct w _ _ _ _ _ _ _ hz,
      denominator,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,pivotInput] <;> ring

/-- A graph-to-rows reduction can discharge either pivot direction using the
associated price family and (14)–(16). -/
theorem pivot_holds {s : Case} {v : Location} {rev : Bool} (w : CheckedPivot)
    {z : ℕ → ℚ} (hz : z 0 = 1)
    {R : Type*} [Fintype R] {y p q : R → ℚ} {i j : R → ℤ}
    (h : Hypotheses y p q i j (pivotInput s z v rev)) :
    (expression s (.pivot v rev w)).eval z ≤ 0 := by
  rw [pivot_correct _ _ _ _ hz]
  apply mul_nonpos_of_nonneg_of_nonpos _ (Pivot.eliminate w.verified h)
  simp only [denominator,U,Scales.unit,M,common,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  exact mul_nonneg (by decide +kernel) (Nat.cast_nonneg _)

end ATSP.Certificate.Tour.Table
