/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Profile
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Averaging the ordered-pair rows

A realization of each endpoint is kept separate even if its names coincide.
The D and V entries, the shared terms at t and u and the scale parameters
are fixed throughout the average.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports Finset

variable {α : Type*} [Fintype α] {μ : α → ℚ}

theorem Profile.mean_const (h : Probability μ) (v : Profile) :
    Profile.mean μ (fun _ => v) = v := by
  simp only [Profile.mean,avg_const h]

theorem avg_comm (μ : α → ℚ) (f : α → α → ℚ) :
    avg μ (fun i => avg μ (f i)) = avg μ (fun j => avg μ (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Profile.into (v : Profile) (p : Port) : ℚ :=
  v.a + match p with
    | .u => v.f | .t => v.k | .z => v.c | .w => v.o

def Profile.outOf (v : Profile) (p : Port) : ℚ :=
  v.b + match p with
    | .u => v.l | .t => v.g | .z => v.d | .w => v.r

theorem into_eq (z : ℕ → ℚ) (v : Location) (p : Port) :
    (v.into p).eval z = (profile z v).into p := by cases p <;> rfl

theorem outOf_eq (z : ℕ → ℚ) (v : Location) (p : Port) :
    (v.outOf p).eval z = (profile z v).outOf p := by cases p <;> rfl

theorem into_avg (μ : α → ℚ) (v : α → Profile) (p : Port) :
    avg μ (fun x => (v x).into p) = (Profile.mean μ v).into p := by
  cases p <;> simp only [Profile.into,avg_add] <;> rfl

theorem outOf_avg (μ : α → ℚ) (v : α → Profile) (p : Port) :
    avg μ (fun x => (v x).outOf p) = (Profile.mean μ v).outOf p := by
  cases p <;> simp only [Profile.outOf,avg_add] <;> rfl

def armAt (i j : Profile) : ArmChoice → ℚ
  | .P => i.P | .S => j.S | .Z => i.c + j.d

def xAt (z : ℕ → ℚ) (i j : Profile) : Code → ℚ
  | .P | .Q | .v | .w => D1.eval z + D2.eval z
  | .r => D1.eval z + j.l + t.b.eval z
  | .s => D1.eval z + i.k + u.a.eval z
  | .h => D1.eval z + j.l + Vz.eval z
  | .b => D1.eval z + i.k + Vw.eval z
  | .m => i.f + j.g + D2.eval z
  | .a => i.f + j.g + Vs.eval z
  | .c => i.f + j.g + Vw.eval z

def yAt (i j : Profile) : Code → ℚ
  | .P | .r => i.P
  | .Q | .s => j.Q
  | .v => i.c + j.d
  | .w => i.o + j.r
  | .h => i.c
  | .b => j.r
  | .m | .a | .c => 0

def zAt (i j : Profile) : Code → ℚ
  | .h => j.d | .b => i.o | _ => 0

def scoreAt (s : Scales.Row) (z : ℕ → ℚ) (i j : Profile) (r : ArmChoice) (k : Code) (p : ℚ) :=
  i.a + j.b + (armAt i j r + p * xAt z i j k +
    rate s.a * yAt i j k + (rate s.a - rate s.l) * zAt i j k +
    (1-rate s.b) * (i.k + j.g))/2

theorem score_eq (s : Scales.Row) (z : ℕ → ℚ) (i j : Location)
    (r : ArmChoice) (k : Code) (p : ℚ) :
    score s z i j r k p = scoreAt s z (profile z i) (profile z j) r k p := by
  have hr : (r.term i j).eval z = armAt (profile z i) (profile z j) r := by cases r <;> rfl
  have hx : charge z i j k = xAt z (profile z i) (profile z j) k := by cases k <;> rfl
  have hy : (k.entries i j).2.1.eval z = yAt (profile z i) (profile z j) k := by
    cases k <;> first | rfl | exact Expr.eval_zero _
  have hz : (k.entries i j).2.2.eval z = zAt (profile z i) (profile z j) k := by
    cases k <;> first | rfl | exact Expr.eval_zero _
  rw [score,hr,hx,hy,hz]
  rfl

theorem score_avg (h : Probability μ) (s : Scales.Row) (z : ℕ → ℚ) (i j : α → Profile)
    (r : ArmChoice) (k : Code) (p : ℚ) :
    avg μ (fun x => scoreAt s z (i x) (j x) r k p) =
      scoreAt s z (Profile.mean μ i) (Profile.mean μ j) r k p := by
  have hr : avg μ (fun x => armAt (i x) (j x) r) =
      armAt (Profile.mean μ i) (Profile.mean μ j) r := by
    cases r <;> simp only [armAt,avg_add] <;> rfl
  have hx : avg μ (fun x => xAt z (i x) (j x) k) =
      xAt z (Profile.mean μ i) (Profile.mean μ j) k := by
    cases k <;> simp only [xAt,avg_add,avg_const h] <;> rfl
  have hy : avg μ (fun x => yAt (i x) (j x) k) =
      yAt (Profile.mean μ i) (Profile.mean μ j) k := by
    cases k <;> simp only [yAt,avg_add,avg_const h] <;> rfl
  have hz : avg μ (fun x => zAt (i x) (j x) k) =
      zAt (Profile.mean μ i) (Profile.mean μ j) k := by
    cases k <;> simp only [zAt,avg_const h] <;> rfl
  simp only [scoreAt,avg_add,avg_div,avg_mul,hr,hx,hy,hz]
  rfl

theorem score_product (h : Probability μ) (s : Scales.Row) (z : ℕ → ℚ) (i j : α → Profile)
    (r : ArmChoice) (k : Code) (p : ℚ) :
    avg μ (fun x => avg μ fun y => scoreAt s z (i x) (j y) r k p) =
      scoreAt s z (Profile.mean μ i) (Profile.mean μ j) r k p := by
  simp only [score_avg h,Profile.mean_const h]

end ATSP.Certificate.Tour.Table
