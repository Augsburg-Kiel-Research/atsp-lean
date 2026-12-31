/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Pivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the pivot verifier in Appendix C.1 -/

@[expose] public section
namespace ATSP.Certificate.Tour

def overlap (x y : ℚ) : ℚ := K*(x+y) - B*x*y

namespace Pivot

def basic (w : Pivot) (p q i j : ℚ) : ℚ :=
  -p*w.u - q*w.v - i*w.i - j*w.j +
  w.pq*overlap p q + w.pi*overlap p i + w.jq*overlap j q + w.ji*overlap j i

def price (w : Pivot) (p q i j : ℚ) : ℚ :=
  w.basic p q i j + (w.terms.map fun v => (v.weight:ℚ)*v.column q i).sum

/-- Substitution of p = z(1-q) in the weighted columns from (14) and (15). -/
def start (w : Pivot) (z i j : ℤ) : Polynomial :=
  let d : ℤ := common
  let pq : ℤ := w.pq
  let pi : ℤ := w.pi
  let jq : ℤ := w.jq
  let ji : ℤ := w.ji
  ⟨1434*d*z*pq,
    d*(400*(z*w.u-w.v)+1034*((1-z)*pq-z*pi+jq)-1434*(z*pq-z*i*pi+j*jq)),
    d*(-400*(z*w.u+i*w.i+j*w.j)+1034*(z*pq+(z+i)*pi+j*jq+(j+i)*ji)-1434*(z*i*pi+i*j*ji))⟩

set_option maxHeartbeats 1500000 in
theorem start_eval (w : Pivot) (z i j : ℤ) (q : ℚ) :
    (w.start z i j).eval q = (400*common:ℚ) * w.basic (z*(1-q)) q i j := by
  simp only [start, Polynomial.eval, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_one, basic, overlap, K, B]
  ring

def addTerms (i : ℤ) (l : ℕ) (s : Polynomial) : List Term → Polynomial
  | [] => s
  | v::vs => (v.poly i l).add (addTerms i l s vs)

theorem addTerms_eval {vs : List Term} {l r : ℕ}
    (hv : vs.all Term.valid = true) (hw : (vs.all fun v => v.whole l r) = true)
    (i : ℤ) (s : Polynomial) {q : ℚ} (lo : l ≤ 1000*q) (hi : 1000*q ≤ r) :
    (addTerms i l s vs).eval q = s.eval q +
      (400*common:ℚ) * (vs.map fun v => (v.weight:ℚ)*v.column q i).sum := by
  induction vs with
  | nil => simp [addTerms]
  | cons v vs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv hw
    rw [addTerms, Polynomial.eval_add, Term.poly_eval hv.1 hw.1 i lo hi, ih hv.2 hw.2]
    simp only [List.map_cons, List.sum_cons]
    ring

def segment (w : Pivot) (l r : ℕ) (z i j : ℤ) : Bool :=
  (addTerms i l (w.start z i j) w.terms).test l r

def flags (f : ℤ → Bool) : Bool := f 0 && f 1

def checks (w : Pivot) (l r : ℕ) : Bool :=
  (w.terms.all fun v => v.whole l r) &&
    flags fun z => flags fun i => flags fun j => w.segment l r z i j

def sweep (w : Pivot) (l : ℕ) : List ℕ → Bool
  | [] => false
  | r::rs => w.checks l r && (decide (1000 ≤ r) || w.sweep r rs)

def check (w : Pivot) (cuts : List ℕ) : Bool :=
  w.terms.all Term.valid && w.sweep 0 cuts

theorem flag_spec {f : ℤ → Bool} (h : flags f = true) {x : ℤ} (hx : x = 0 ∨ x = 1) :
    f x = true := by
  rw [flags, Bool.and_eq_true] at h
  rcases hx with rfl | rfl
  · exact h.1
  · exact h.2

private theorem covers (w : Pivot) (l : ℕ) (cuts : List ℕ)
    (h : w.sweep l cuts = true) (q : ℚ) (lo : l ≤ 1000*q) (hi : 1000*q ≤ 1000) :
    ∃ a b : ℕ, (a : ℚ) ≤ 1000*q ∧ 1000*q ≤ b ∧ w.checks a b = true := by
  induction cuts generalizing l with
  | nil => simp [sweep] at h
  | cons r rs ih =>
    simp only [sweep, Bool.and_eq_true] at h
    rcases le_or_gt (1000*q) (r : ℚ) with hl | hr
    · exact ⟨l,r,lo,hl,h.1⟩
    · rcases Bool.or_eq_true_iff.mp h.2 with done | next
      · have hb : (1000:ℚ) ≤ r := by exact_mod_cast (of_decide_eq_true done)
        linarith
      · exact ih r next hr.le

theorem extremal {w : Pivot} {cuts : List ℕ} (ht : w.check cuts = true)
    {z i j : ℤ} (hz : z = 0 ∨ z = 1) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1)
    {q : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ w.price (z*(1-q)) q i j := by
  rw [check, Bool.and_eq_true] at ht
  obtain ⟨l,r,lo,hr,h⟩ := covers w 0 cuts ht.2 q (by norm_num; linarith) (by linarith)
  rw [checks, Bool.and_eq_true] at h
  have hh := flag_spec (flag_spec (flag_spec h.2 hz) hi) hj
  unfold segment at hh
  have hp := Polynomial.sound hh lo hr
  rw [addTerms_eval ht.1 h.1 i _ lo hr, start_eval, ← mul_add] at hp
  exact nonneg_of_mul_nonneg_right hp (by decide +kernel)

/-- The test covers every pivot column on the entire price triangle. -/
theorem price_nonneg {w : Pivot} {cuts : List ℕ} (ht : w.check cuts = true)
    {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q ≤ 1) {i j : ℤ}
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
    0 ≤ w.price p q i j := by
  let u := fun t : ℚ => -(w.u:ℚ)+(K-B*t)*w.pq+(K-B*i)*w.pi
  let v := fun t : ℚ => w.price 0 t i j
  have aff (x y : ℚ) : w.price x y i j = u y * x + v y := by
    unfold u v price basic overlap
    ring
  rw [aff]
  apply affine_triangle_nonneg _ _ hp hq hpq
  · intro y hy hy'
    simpa [v] using extremal ht (z := 0) (.inl rfl) hi hj hy hy'
  · intro y hy hy'
    rw [← aff]
    simpa using extremal ht (z := 1) (.inr rfl) hi hj hy hy'

end Pivot
end ATSP.Certificate.Tour
