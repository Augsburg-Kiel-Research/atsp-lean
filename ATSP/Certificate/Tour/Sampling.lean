/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Model
import Mathlib.Data.Fintype.BigOperators

/-!
# Sampling lower labels and two maximizing halves

The four normalized laws use the actual label positions. Independent copies
of this product are used only when averaging the pointwise estimates.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports Finset

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}

def independent (p : I → ℚ) (q : O → ℚ) (u : I × O) := p u.1 * q u.2

theorem independent_law {p : I → ℚ} {q : O → ℚ} (hp : Probability p) (hq : Probability q) :
    Probability (independent p q) := by
  refine ⟨fun _ => mul_nonneg (hp.nn _) (hq.nn _),?_⟩
  simp only [Fintype.sum_prod_type,independent,← mul_sum,hq.total,mul_one,hp.total]

theorem independent_avg (p : I → ℚ) (q : O → ℚ) (f : I × O → ℚ) :
    avg (independent p q) f = avg p (fun x => avg q (fun y => f (x,y))) := by
  simp only [avg,Fintype.sum_prod_type,independent,mul_sum,mul_assoc]

namespace Model

variable {L : Labels I V s} {R : Labels O V s} {G : Geometry V}
    (M : Model L R G) (x₀ y₀ : V)

abbrev Samples (I O : Type*) := (I × O) × (I × O)

def zLaw (i : I) := 2 * (M.input y₀).half i

def wLaw (i : O) := 2 * (M.output x₀).half i

def law : Samples I O → ℚ :=
  independent (independent L.lower R.lower) (independent (M.zLaw y₀) (M.wLaw x₀))

theorem z_law : Probability (M.zLaw y₀) := (M.input y₀).top.toSelection.double.1

theorem w_law : Probability (M.wLaw x₀) := (M.output x₀).top.toSelection.double.1

theorem probability : Probability (M.law x₀ y₀) :=
  independent_law (independent_law L.lower_law R.lower_law)
    (independent_law (M.z_law _) (M.w_law _))

def baseDraw (L : Labels I V s) (R : Labels O V s) (x₀ y₀ : V) (w : Samples I O) :
    Base → V
  | .x => x₀
  | .y => y₀
  | .u => L.loc w.1.1
  | .t => R.loc w.1.2
  | .z => L.loc w.2.1
  | .w => R.loc w.2.2

def draw (L : Labels I V s) (R : Labels O V s) (G : Geometry V) (x₀ y₀ : V)
    (v : Location) (w : Samples I O) : V :=
  match v with
  | .centre b => baseDraw L R x₀ y₀ w b
  | .before b => G.pred (baseDraw L R x₀ y₀ w b)
  | .after b => G.succ (baseDraw L R x₀ y₀ w b)

def names : Names (Samples I O) V :=
  ⟨M.law x₀ y₀,M.probability x₀ y₀,draw L R G x₀ y₀,M.value x₀ y₀,G.length,x₀,y₀⟩

theorem port_average (f : V → ℚ) (p : Port) :
    avg (M.law x₀ y₀) (fun w => f (draw L R G x₀ y₀ p.atVertex w)) =
      match p with
      | .u => L.lowGain f
      | .t => R.lowGain f
      | .z => L.highGain f (M.input y₀).half
      | .w => R.highGain f (M.output x₀).half := by
  cases p <;>
    simp only [law,independent_avg,Port.atVertex,draw,baseDraw,
      avg_const L.lower_law,avg_const R.lower_law,avg_const (M.z_law y₀),avg_const (M.w_law x₀)]
  · rfl
  · rfl
  · exact L.high_eq f _
  · exact R.high_eq f _

end Model
end ATSP.Certificate.Tour.Table
