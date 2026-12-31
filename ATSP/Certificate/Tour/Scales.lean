/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.ScaleLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Verifying (6) and the upper bound on the mean

A row stores the numerators of its four real parameters, a ratio selector,
and lower and upper enclosures of the next scale in units of 10⁻¹⁵.
All bounds on the cumulative logarithmic sum are computed in Lean.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Scales

structure Row where
  l : ℕ
  a : ℕ
  b : ℕ
  e : ℕ
  ratio : Ratio
  nextLo : ℕ
  nextHi : ℕ

noncomputable def fraction (x : ℕ) : ℝ := x / (unit:ℝ)

/-- The first argument in the recursion is the previous lambda, initially zero.
The second is the current scale and the third is the preceding logarithmic sum. -/
def Valid (prev t q : ℝ) : List Row → Prop
  | [] => t ≤ 27/10 ∧ 1 ≤ prev+q ∧ prev+q ≤ 1+1/100000000 ∧
      prev*t + 717/200 + 4/100000000 < 5664071/1000000
  | w::ws =>
    let L := fraction w.l
    let A := fraction w.a
    let B := fraction w.b
    let E := fraction w.e
    let r := w.ratio.value
    let q' := q + L * Real.log r
    0 < L ∧ prev ≤ L ∧ L < 1 ∧ 1 < r ∧ L ≤ A ∧ A ≤ B ∧ B ≤ 1 ∧
    A ≤ L + q ∧ min 1 (L + q') ≤ B ∧ (ws = [] → B = 1) ∧
    1/t ≤ E ∧ E ≤ 1/2 ∧ Valid L (t*r) q' ws

structure State where
  prev : ℕ
  beta : ℕ
  tl : ℕ
  th : ℕ
  ql : ℕ
  qh : ℕ

def initial : State := ⟨0,0,2*prec,2*prec,0,0⟩

def advance (s : State) (w : Row) : State :=
  ⟨w.l,w.b,w.nextLo,w.nextHi,s.ql+w.l*w.ratio.lo,s.qh+w.l*w.ratio.hi⟩

def step (s : State) (w : Row) : Bool :=
  decide (0 < w.l ∧ s.prev ≤ w.l ∧ w.l < unit ∧ w.l ≤ w.a ∧ w.a ≤ w.b ∧
    w.b ≤ unit ∧ w.a*prec ≤ w.l*prec + s.ql ∧
    (unit ≤ w.b ∨ w.l*prec + (advance s w).qh ≤ w.b*prec) ∧
    unit*prec ≤ w.e*s.tl ∧ 2*w.e ≤ unit ∧
    w.nextLo*unit ≤ s.tl*w.ratio.num ∧ s.th*w.ratio.num ≤ w.nextHi*unit)

def finish (s : State) : Bool :=
  decide (s.beta = unit ∧ 10*s.th ≤ 27*prec ∧
    unit*prec ≤ s.prev*prec + s.ql ∧
    100000000*(s.prev*prec+s.qh) ≤ 100000001*(unit*prec) ∧
    100000000*(s.prev*s.th) < 207907096*(unit*prec))

def check (s : State) : List Row → Bool
  | [] => finish s
  | w::ws => step s w && check (advance s w) ws

structure Encloses (s : State) (t q : ℝ) : Prop where
  pos : 0 < t
  tlo : (s.tl:ℝ) ≤ t * prec
  thi : t * prec ≤ s.th
  qlo : (s.ql:ℝ) ≤ q * (unit*prec:ℝ)
  qhi : q * (unit*prec:ℝ) ≤ s.qh

private theorem next_time {s : State} {t q : ℝ} (h : Encloses s t q) {w : Row}
    (hl : w.nextLo*unit ≤ s.tl*w.ratio.num) (hh : s.th*w.ratio.num ≤ w.nextHi*unit) :
    (w.nextLo:ℝ) ≤ t*w.ratio.value*prec ∧ t*w.ratio.value*prec ≤ w.nextHi := by
  have ha : (w.nextLo:ℝ)*unit ≤ s.tl*(w.ratio.num:ℝ) := by exact_mod_cast hl
  have hb : (s.th:ℝ)*w.ratio.num ≤ w.nextHi*(unit:ℝ) := by exact_mod_cast hh
  have lo := mul_le_mul_of_nonneg_right h.tlo (Nat.cast_nonneg (α := ℝ) w.ratio.num)
  have hi := mul_le_mul_of_nonneg_right h.thi (Nat.cast_nonneg (α := ℝ) w.ratio.num)
  norm_num [Ratio.value,unit] at ha hb ⊢
  constructor <;> linarith only [ha,hb,lo,hi]

private theorem next_state {s : State} {t q : ℝ} (h : Encloses s t q) {w : Row}
    (hl : w.nextLo*unit ≤ s.tl*w.ratio.num) (hh : s.th*w.ratio.num ≤ w.nextHi*unit) :
    Encloses (advance s w) (t*w.ratio.value) (q+fraction w.l*Real.log w.ratio.value) := by
  obtain ⟨lo,hi⟩ := next_time h hl hh
  have ll := mul_le_mul_of_nonneg_left w.ratio.log_bounds.1 (Nat.cast_nonneg (α := ℝ) w.l)
  have lh := mul_le_mul_of_nonneg_left w.ratio.log_bounds.2 (Nat.cast_nonneg (α := ℝ) w.l)
  refine ⟨mul_pos h.pos (zero_lt_one.trans w.ratio.one_lt),lo,hi,?_,?_⟩
  · have hh' := h.qlo
    norm_num [advance, fraction, unit] at hh' ⊢
    linarith only [hh', ll]
  · have hh' := h.qhi
    norm_num [advance, fraction, unit] at hh' ⊢
    linarith only [hh', lh]

private theorem done {s : State} {t q : ℝ} (h : Encloses s t q)
    (hc : finish s = true) : Valid (fraction s.prev) t q [] := by
  unfold finish at hc
  obtain ⟨_,ht,hl,hh,hc'⟩ := of_decide_eq_true hc
  have ct : 10*(s.th:ℝ) ≤ 27*prec := by exact_mod_cast ht
  have cl : (unit:ℝ)*prec ≤ s.prev*(prec:ℝ)+s.ql := by exact_mod_cast hl
  have ch : 100000000*(s.prev*(prec:ℝ)+s.qh) ≤ 100000001*(unit*(prec:ℝ)) := by exact_mod_cast hh
  have cb : 100000000*(s.prev*(s.th:ℝ)) < 207907096*(unit*(prec:ℝ)) := by exact_mod_cast hc'
  have cp := mul_le_mul_of_nonneg_left h.thi (Nat.cast_nonneg (α := ℝ) s.prev)
  have l := h.qlo
  have u := h.qhi
  have v := h.thi
  rw [Valid]
  norm_num [prec,unit,fraction] at ct cl ch cb cp l u v ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ct,v]
  · linarith only [cl,l]
  · linarith only [ch,u]
  · linarith only [cb,cp]

set_option maxHeartbeats 600000 in
theorem sound {s : State} {t q : ℝ} (h : Encloses s t q) {ws : List Row}
    (hc : check s ws = true) : Valid (fraction s.prev) t q ws := by
  induction ws generalizing s t q with
  | nil => exact done h hc
  | cons w ws ih =>
    rw [check, Bool.and_eq_true] at hc
    have hs := hc.1
    unfold step at hs
    obtain ⟨hp,hprev,hl,ha,hb,hb',ha',hu,he,he',htl,hth⟩ := of_decide_eq_true hs
    have hn := next_state h htl hth
    rw [Valid]
    refine ⟨?_,?_,?_,w.ratio.one_lt,?_,?_,?_,?_,?_,?_,?_,?_,ih hn hc.2⟩
    · exact div_pos (by exact_mod_cast hp) (by norm_num [unit])
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hprev) (Nat.cast_nonneg _)
    · rw [fraction, div_lt_one (by norm_num [unit] : (0:ℝ) < unit)]
      exact_mod_cast hl
    · exact div_le_div_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (Nat.cast_nonneg _)
    · rw [fraction, div_le_one (by norm_num [unit] : (0:ℝ) < unit)]
      exact_mod_cast hb'
    · have h1 : (w.a:ℝ)*prec ≤ w.l*(prec:ℝ)+s.ql := by exact_mod_cast ha'
      have h2 := h.qlo
      norm_num [fraction,unit,prec] at h1 h2 ⊢
      linarith only [h1,h2]
    · rcases hu with hu | hu
      · apply (min_le_left _ _).trans
        rw [fraction, one_le_div (by norm_num [unit] : (0:ℝ) < unit)]
        exact_mod_cast hu
      · apply (min_le_right _ _).trans
        have h1 : (w.l:ℝ)*prec+(advance s w).qh ≤ w.b*(prec:ℝ) := by exact_mod_cast hu
        have h2 := hn.qhi
        norm_num [fraction,unit,prec] at h1 h2 ⊢
        linarith only [h1,h2]
    · intro hw
      subst ws
      have hend := hc.2
      rw [check,finish] at hend
      have heq : w.b = unit := (of_decide_eq_true hend).1
      rw [fraction, heq, div_self (by norm_num [unit] : (unit:ℝ) ≠ 0)]
    · rw [div_le_iff₀ h.pos]
      have h1 : (unit:ℝ)*prec ≤ w.e*(s.tl:ℝ) := by exact_mod_cast he
      have h2 := mul_le_mul_of_nonneg_left h.tlo (Nat.cast_nonneg (α := ℝ) w.e)
      norm_num [fraction,unit,prec] at h1 h2 ⊢
      linarith only [h1,h2]
    · have h1 : 2*(w.e:ℝ) ≤ unit := by exact_mod_cast he'
      norm_num [fraction,unit] at h1 ⊢
      linarith only [h1]

theorem valid_of_check {ws : List Row} (hc : check initial ws = true) : Valid 0 2 0 ws := by
  have h : Encloses initial 2 0 := by constructor <;> norm_num [initial,unit,prec]
  simpa only [fraction,initial,Nat.cast_zero,zero_div] using sound h hc

end ATSP.Certificate.Tour.Scales
