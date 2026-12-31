/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.FirstGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compulsory, outside and private savings at one scale

The separate bounds in Steps 2 and 3 of Lemma 4 imply the pointwise
charge comparison used by the averaging argument. All eleven choices
are made before averaging.
-/

@[expose] public section
noncomputable section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale

def outside (z : ℕ → ℚ) (i j : Profile) : Code → ℚ
  | .m | .a | .c => i.f + j.g
  | _ => D1.eval z

def inside (z : ℕ → ℚ) : Code → ℚ
  | .P | .Q | .v | .w | .m => D2.eval z
  | .r => t.b.eval z
  | .s => u.a.eval z
  | .h => Vz.eval z
  | .b | .c => Vw.eval z
  | .a => Vs.eval z

def bonus (i j : Profile) : Code → ℚ
  | .r | .h => j.l
  | .s | .b => i.k
  | _ => 0

def deduction (i j : Profile) (θ : ℝ) : Code → ℝ
  | .P => i.P
  | .Q => j.Q
  | .v => i.c + j.d
  | .w => i.o + j.r
  | .r => i.P + θ*j.l
  | .s => j.Q + θ*i.k
  | .h => i.c + θ*j.l + (1-θ)*j.d
  | .b => j.r + θ*i.k + (1-θ)*i.o
  | .m | .a | .c => 0

theorem x_parts (z : ℕ → ℚ) (i j : Profile) (k : Code) :
    xAt z i j k = outside z i j k + inside z k + bonus i j k := by
  cases k <;> simp only [xAt,outside,inside,bonus,add_zero] <;> ring

theorem deduction_parts (i j : Profile) (θ : ℝ) (k : Code) :
    deduction i j θ k = yAt i j k + θ*bonus i j k + (1-θ)*zAt i j k := by
  cases k <;> simp [deduction,yAt,zAt,bonus]

structure ScaleParts (d e W : ℚ) (i j : Profile) (z : ℕ → ℚ)
    (r : ArmChoice) (k : Code) (a : ℝ) (f : Charge) : Prop where
  opposite : f a true ≤ W + (2-(i.a:ℝ)-j.b) - armAt i j r
  high : 1 ≤ a*e → f a false ≤ W + (2-(i.a:ℝ)-j.b) - (i.k+j.g:ℚ)
  low : a*e < 1 → f a false ≤ W + (2-(i.a:ℝ)-j.b) +
    a*d*(1-outside z i j k) + a*d*(1-inside z k) - deduction i j (a*d) k

theorem ScaleParts.compare {d e W : ℚ} {i j : Profile} {z : ℕ → ℚ}
    {r : ArmChoice} {k : Code} {a : ℝ} {f : Charge} (h : ScaleParts d e W i j z r k a f) :
    f a false + f a true ≤
      2*((W:ℝ) + (2-i.a-j.b)) - armAt i j r +
        excess d e (i.k+j.g:ℚ) (xAt z i j k) (yAt i j k) (zAt i j k) a := by
  rcases lt_or_ge (a*(e:ℝ)) 1 with hl|hh
  · have hc := h.low hl
    rw [deduction_parts] at hc
    rw [x_parts,excess,ite_eq_left hl]
    simp only [Rat.cast_add]
    linarith only [hc,h.opposite]
  · rw [excess,ite_eq_right hh.not_gt]
    linarith only [h.high hh,h.opposite]

theorem Model.estimate_of_parts {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V} {M : Model L R G}
    {d e W : ℚ} {a b x₀ y₀ : V} {r : ArmChoice} {k : Code} {f : Charge}
    (h : ∀ t, 2 ≤ t → t < 3 → ScaleParts d e W (M.value x₀ y₀ a) (M.value x₀ y₀ b)
      ((M.names x₀ y₀).point 0 0) r k t f) :
    M.GateEstimate d e W a b x₀ y₀ r k f := fun t hl hu => (h t hl hu).compare

end ATSP.Certificate.Tour.Table
