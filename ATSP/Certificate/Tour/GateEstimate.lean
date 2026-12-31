/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.GateBounds
public import ATSP.Scale.Gates
public import ATSP.Scale.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relating the rational reference moment to the first gate

A selected large moment supplies both lower-mass hypotheses of the
certificate. The same row's rational table entry is the real deduction
in the expected gate charge.
-/

@[expose] public section
noncomputable section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale

theorem cast_rate (n : ℕ) : (rate n:ℝ) = Scales.fraction n := by
  simp [rate,U,Scales.fraction]

variable {T : Finset ℝ} {d e : ℚ} {s : Scales.Row}

/-- Selection conditions for the large-load branch. -/
structure Large (T : Finset ℝ) (s : Scales.Row) (d e : ℚ) : Prop where
  nn : 0 ≤ d
  order : d ≤ e
  pos : 0 < e
  half : e < 1/2
  threshold : 1/(e:ℝ) ∈ T
  selected : Selected (1/(e:ℝ)) 2 Scales.rows s
  large : eta + eps < reference Scales.rows s d e

def momentQ (s : Scales.Row) (d e : ℚ) := referenceQ Scales.rows s d e

theorem cast_moment : (momentQ s d e:ℝ) = reference Scales.rows s d e :=
  referenceQ_cast _ _ _ _

structure Parameters (s : Scales.Row) (d e : ℚ) : Prop where
  input : 27/100 ≤ d ∧ d ≤ rate s.e
  output : 27/100 ≤ e ∧ e ≤ rate s.e
  interval : offset < momentQ s d e ∧ momentQ s d e ≤ rate s.l

theorem Large.parameters (h : Large T s d e) (D : Distribution T Scales.rows) :
    Parameters s d e := by
  have hd : (0:ℝ) ≤ d := by exact_mod_cast h.nn
  have he : (0:ℝ) < e := by exact_mod_cast h.pos
  have ho : (d:ℝ) ≤ e := by exact_mod_cast h.order
  have hh : (e:ℝ) < 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr h.half
  obtain ⟨w,hs,_,_,_,hu,_,lo,_,hi⟩ := D.threshold hd ho he hh h.threshold
  obtain rfl := h.selected.unique hs
  have hm := D.lower_mass hd ho (e := e) (by linarith only [lo,h.large])
  have hv : e ≤ rate s.e := by rwa [← Rat.cast_le (K := ℝ),cast_rate]
  refine ⟨⟨?_,h.order.trans hv⟩,⟨?_,hv⟩,?_,?_⟩
  · rw [← Rat.cast_le (K := ℝ),Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
    exact hm.1.le
  · rw [← Rat.cast_le (K := ℝ),Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat]
    exact hm.2.le
  · rw [← Rat.cast_lt (K := ℝ),cast_moment]
    exact lt_trans (by norm_num [eta,eps,offset,allowance,B]) h.large
  · rwa [← Rat.cast_le (K := ℝ),cast_moment,cast_rate]

theorem entry_cast (z : ℕ → ℚ) (i j : Profile) (r : ArmChoice) (k : Code) (p : ℚ) :
    (scoreAt s z i j r k p:ℝ) = reduction s p i.a j.b (armAt i j r) (i.k+j.g:ℚ)
      (xAt z i j k) (yAt i j k) (zAt i j k) := by
  simp only [scoreAt,reduction,Scale.saving,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,cast_rate]
  ring

namespace Model

variable {I O V : Type*} [Fintype I] [Fintype O]
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V} (M : Model L R G)

/-- Pointwise charge comparison, prior to the expectation over the scale. -/
def GateEstimate (d e W : ℚ) (a b x₀ y₀ : V) (r : ArmChoice) (k : Code)
    (f : Charge) : Prop :=
  let i := M.value x₀ y₀ a
  let j := M.value x₀ y₀ b
  let X := xAt ((M.names x₀ y₀).point 0 0) i j k
  ∀ t, 2 ≤ t → t < 3 → f t false + f t true ≤
    2*((W:ℝ) + (2-i.a-j.b)) - armAt i j r +
      excess d e (i.k+j.g:ℚ) X (yAt i j k) (zAt i j k) t

variable {M}

theorem GateEstimate.mean (D : Distribution T Scales.rows) (h : Large T s d e)
    {W : ℚ} {a b x₀ y₀ : V} {r : ArmChoice} {k : Code} {f : Charge}
    (hc : M.GateEstimate d e W a b x₀ y₀ r k f) :
    expectation D.law f ≤ (W:ℝ) + 2 + momentQ s d e + eps/2 -
      (M.entry (momentQ s d e) a b x₀ y₀ r k:ℝ) := by
  have hi := M.value_box x₀ y₀ a
  have hj := M.value_box x₀ y₀ b
  have hh : 0 ≤ (M.value x₀ y₀ a).k + (M.value x₀ y₀ b).g :=
    add_nonneg (hi 8).1 (hj 9).1
  rw [entry,entry_cast,cast_moment]
  apply D.first_gate _ _ _ _ h.threshold h.selected _ _ _ _ f hc
  · exact_mod_cast h.nn
  · exact_mod_cast h.order
  · exact_mod_cast h.pos
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr h.half
  · exact_mod_cast hh
  · exact_mod_cast M.x_le x₀ y₀ a b k
  · exact_mod_cast yAt_nonneg hi hj k
  · exact_mod_cast zAt_nonneg hi hj k

end Model
end ATSP.Certificate.Tour.Table
