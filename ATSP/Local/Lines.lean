/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Choices
public import ATSP.Scale.Search
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rational affine bounds for the chosen Table 2 entries

The two coefficients can be evaluated at either endpoint of the
interval using the common pattern of low decisions. The left limit
has exactly the same coefficients as the open interval.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

abbrev Lines := Finset ℚ → Bool → ℚ × ℚ

def evaluate (f : Lines) (T : Finset ℚ) (p : Scale.Test) (o : Bool) : ℚ :=
  let a := f (Scale.patternQ T p) o
  a.1 + p.1*a.2

noncomputable def lift (f : Lines) : Scale.Lines :=
  fun T o => ((f T o).1,(f T o).2)

theorem evaluate_cast (f : Lines) (T : Finset ℚ) (p : Scale.Test) (o : Bool) :
    (evaluate f T p o : ℝ) = Scale.trial (lift f) T p o := by
  simp [evaluate,Scale.trial,Scale.linear,lift]

def lowAt (e : ℚ) (P : Finset ℚ) : Prop := e = 0 ∨ 1/e ∈ P
instance (e : ℚ) (P : Finset ℚ) : Decidable (lowAt e P) := by
  unfold lowAt
  infer_instance

theorem lowAt_iff {e : ℚ} {T : Finset ℚ} (he : 0 ≤ e) (h : 1/e ∈ T) (σ : ℝ) :
    lowAt e (Scale.pattern T σ) ↔ σ * (e:ℝ) < 1 := by
  rcases he.eq_or_lt with hz|hp
  · subst e
    simp [lowAt]
  simp only [lowAt,hp.ne',false_or,Scale.pattern,mem_filter,h,true_and,
    Rat.cast_div,Rat.cast_one,lt_div_iff₀ (show 0 < (e:ℝ) by exact_mod_cast hp)]

def quoted (L W d e a b R H X Y A₂ : ℚ) : Lines := by
  exact fun P o =>
    let base := W + (2-a-b)
    if o then (L*(base-R),0)
    else if lowAt e P then (L*(base-Y-A₂),L*d*(2-X+A₂))
    else (L*(base-H),0)

theorem quoted_eq {T : Finset ℚ} {L e : ℚ} (hl : 0 < L)
    (he : 0 ≤ e) (h : 1/e ∈ T) (W d a b R H X Y A₂ : ℚ) (σ : ℝ) :
    let f := Scale.value (lift (quoted L W d e a b R H X Y A₂)) T
    f σ false / L + f σ true / L =
      2*((W:ℝ)+(2-a-b)) - R + Scale.excess d e H X Y A₂ σ := by
  have hn : (L:ℝ) ≠ 0 := (by exact_mod_cast hl : 0 < (L:ℝ)).ne'
  simp only [Scale.value,Scale.linear,lift,quoted,Bool.false_eq_true,↓reduceIte,
    lowAt_iff he h,Scale.excess]
  split <;> push_cast <;> field_simp <;> ring

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {Q : Finset ℚ}

def GenericDecision.lines (a : GenericDecision x φ Y S T) : Lines :=
  let M := a.m.model
  let i := M.value a.x₀ a.y₀ a.H.start
  let j := M.value a.x₀ a.y₀ a.H.stop
  let z := (M.names a.x₀ a.y₀).point 0 0
  quoted a.L (fare (localPrice Y S T a.L) a.H.start a.H.trail)
    (incoming φ T) (outgoing φ T) i.a j.b (Table.armAt i j a.r) (i.k+j.g)
    (Table.xAt z i j a.k) (Table.yAt i j a.k) (Table.zAt i j a.k)

theorem Decision.cost_bound (a : Decision x φ Y S T)
    (D : Scale.Distribution (Scale.cuts Q) Scales.rows)
    (cut : 1/outgoing φ T ∈ Q) (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π) :
    Scale.expectation D.law (Scale.value (lift a.lines) Q) ≤ Scale.allowance *
      (coverage (residual Y S) a.H.start a.H.trail : ℝ) := by
  apply a.m.bound D a.dpos a.order a.low cut a.row ht h a.pos a.good
  exact fun σ _ _ => (quoted_eq a.pos (a.dpos.le.trans a.order) cut _ _ _ _ _ _ _ _ _ σ).le

end ATSP.Local
