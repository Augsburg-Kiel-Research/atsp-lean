/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Bands
import Mathlib.Tactic.Linarith

/-!
# Replacing the common moment in the ordered-pair rows

The pair inequalities are assumed only at the actual moment p. The
deterministic endpoints force an upper bound on the X coefficient there.
The codes involving D₁, D₂, Vw, and Vs transfer that bound to every other
pair, with an additive loss of at most two. This yields (20) and (21) with
the same slack in every row.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

def offset : ℚ := B - 3 - 1/100000000

theorem offset_pos : 0 < offset := by decide +kernel

def charge (z : ℕ → ℚ) (i j : Location) (k : Code) :=
  (k.entries i j).1.eval z

def score (s : Scales.Row) (z : ℕ → ℚ) (i j : Location) (r : ArmChoice) (k : Code) (p : ℚ) :=
  i.a.eval z + j.b.eval z + ((r.term i j).eval z + p * charge z i j k +
    rate s.a * (k.entries i j).2.1.eval z +
    (rate s.a - rate s.l) * (k.entries i j).2.2.eval z +
    (1-rate s.b) * (i.k.eval z + j.g.eval z))/2

def saving (z : ℕ → ℚ) : Option Expr → ℚ
  | none => -xi.eval z
  | some d => K*d.eval z

/-- Inputs before replacing p by the scale row's lambda. Vz and Vw are
distance savings, so the two extra upper bounds follow from nonnegative
distances. -/
structure PairRows (s : Scales.Row) (z : ℕ → ℚ) (p : ℚ) : Prop where
  positive : offset < p
  level : p ≤ rate s.l
  slackEq : slack.eval z = rate s.l - p
  vz : Vz.eval z ≤ 1
  vw : Vw.eval z ≤ 1
  cost : ∀ (ij : Pair) (r : ArmChoice) (k : Code),
    score s z ij.arguments.1 ij.arguments.2.1 r k p ≤ p-offset + saving z ij.arguments.2.2

variable {s : Scales.Row} {z : ℕ → ℚ} {p : ℚ}

theorem PairRows.lambda_pos (h : PairRows s z p) : 0 < rate s.l :=
  (offset_pos.trans h.positive).trans_le h.level

theorem score_bound (hb : Bounds s) (hz : ∀ n, 0 ≤ z n)
    (i j : Location) (r : ArmChoice) (k : Code) (p : ℚ) :
    p * charge z i j k/2 ≤ score s z i j r k p := by
  have hr : 0 ≤ (r.term i j).eval z := by
    cases r
    · exact hz _
    · exact hz _
    · exact add_nonneg (hz _) (hz _)
  have hy : 0 ≤ (k.entries i j).2.1.eval z := by
    cases k <;> simp only [Code.entries,Expr.eval_add,Expr.eval_zero]
    · exact hz _
    · exact hz _
    · exact add_nonneg (hz _) (hz _)
    · exact add_nonneg (hz _) (hz _)
    · exact hz _
    · exact hz _
    · exact hz _
    · exact hz _
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hz' : 0 ≤ (k.entries i j).2.2.eval z := by
    cases k <;> simp only [Code.entries,Expr.eval_zero,le_refl] <;> exact hz _
  have ha : 0 ≤ rate s.a * (k.entries i j).2.1.eval z := mul_nonneg (rate_nonneg _) hy
  have hl := mul_nonneg (sub_nonneg.mpr hb.alpha) hz'
  have hu : 0 ≤ (1-rate s.b) * (i.k.eval z + j.g.eval z) :=
    mul_nonneg (sub_nonneg.mpr hb.beta) (add_nonneg (hz _) (hz _))
  have hi : 0 ≤ i.a.eval z := hz _
  have hj : 0 ≤ j.b.eval z := hz _
  unfold score
  linarith only [hr,ha,hl,hu,hi,hj]

theorem PairRows.main_bound (h : PairRows s z p) (hb : Bounds s)
    (hz : ∀ n, 0 ≤ z n) (k : Code) :
    charge z x y k/2 ≤ 1-offset/rate s.l := by
  have hp := offset_pos.trans h.positive
  have hc : score s z x y .P k p ≤ p-offset + -xi.eval z := h.cost .main .P k
  have hx : 0 ≤ xi.eval z := hz _
  calc
    _ ≤ 1 - offset/p := by
      apply le_of_mul_le_mul_left _ hp
      rw [mul_sub,mul_one,mul_div_cancel₀ _ hp.ne']
      linarith only [hc,hx,score_bound hb hz x y .P k p]
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left offset_pos.le hp h.level) _

theorem PairRows.other_bound (h : PairRows s z p) (hb : Bounds s)
    (hz : ∀ n, 0 ≤ z n ∧ z n ≤ 1) (i j : Location) (k : Code) :
    charge z i j k/2 ≤ 1 + (1-offset/rate s.l) := by
  let c := 1 - offset/rate s.l
  have hm := h.main_bound hb (fun n => (hz n).1)
  have hd : D1.eval z + D2.eval z ≤ 2*c := by
    have hh : (D1.eval z + D2.eval z)/2 ≤ c := hm .P
    linarith only [hh]
  have hn : 0 ≤ x.f.eval z + y.g.eval z := add_nonneg (hz _).1 (hz _).1
  have hv : Vs.eval z ≤ 2*c := by
    have hh : (x.f.eval z + y.g.eval z + Vs.eval z)/2 ≤ c := hm .a
    linarith only [hh,hn]
  have hw : Vw.eval z ≤ 2*c := by
    have hh : (x.f.eval z + y.g.eval z + Vw.eval z)/2 ≤ c := hm .c
    linarith only [hh,hn]
  have h1 : 0 ≤ D1.eval z := add_nonneg (hz _).1 (hz _).1
  have h2 : 0 ≤ D2.eval z := add_nonneg (hz _).1 (hz _).1
  have hj : j.l.eval z ≤ 1 := (hz _).2
  have hi : i.k.eval z ≤ 1 := (hz _).2
  have ht : t.b.eval z ≤ 1 := (hz _).2
  have hu : u.a.eval z ≤ 1 := (hz _).2
  have hf : i.f.eval z ≤ 1 := (hz _).2
  have hg : j.g.eval z ≤ 1 := (hz _).2
  change _ ≤ 1 + c
  cases k <;> simp only [charge,Code.entries,Expr.eval_add]
  · linarith only [hd]
  · linarith only [hd]
  · linarith only [hd]
  · linarith only [hd]
  · linarith only [hd,h2,hj,ht]
  · linarith only [hd,h2,hi,hu]
  · linarith only [hd,h2,hj,h.vz]
  · linarith only [hd,h2,hi,h.vw]
  · linarith only [hd,h1,hf,hg]
  · linarith only [hv,hf,hg]
  · linarith only [hw,hf,hg]

def adjusted (s : Scales.Row) (z : ℕ → ℚ) (i j : Location) (d : Option Expr)
    (r : ArmChoice) (k : Code) :=
  score s z i j r k (rate s.l) - (rate s.l - offset + saving z d) +
    (offset/rate s.l - (if d.isSome then 1 else 0)) * slack.eval z

theorem PairRows.adjust (h : PairRows s z p) (hb : Bounds s)
    (hz : ∀ n, 0 ≤ z n ∧ z n ≤ 1) (ij : Pair) (r : ArmChoice) (k : Code) :
    adjusted s z ij.arguments.1 ij.arguments.2.1 ij.arguments.2.2 r k ≤ 0 := by
  have ht : charge z ij.arguments.1 ij.arguments.2.1 k/2 ≤
      (if ij.arguments.2.2.isSome then 1 else 0) + (1-offset/rate s.l) := by
    cases ij
    · simpa only [Pair.arguments,Option.isSome_none,Bool.false_eq_true,↓reduceIte,zero_add]
        using h.main_bound hb (fun n => (hz n).1) k
    all_goals exact h.other_bound hb hz _ _ k
  have hp := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h.level)
  have hc := h.cost ij r k
  unfold adjusted
  rw [h.slackEq]
  unfold score at hc ⊢
  linarith only [hp,hc]

end ATSP.Certificate.Tour.Table
