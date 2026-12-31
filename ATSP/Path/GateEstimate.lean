/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.GateSchedule
public import ATSP.Path.ShortEndpoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Expected cost of the selected first-gate actions -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open Prices Deletion ATSP.Certificate.Tour

variable {Q : Finset ℚ} {L W A d e a b R H X Y U : ℚ}

theorem first_mean (D : ShortLaw (Scale.cuts Q))
    (hl : 0 < L) (hd : 0 < d) (he : d ≤ e) (hr : 1/e ∈ Q)
    (hh : 0 ≤ H) (hy : 0 ≤ Y) (hu : U ≤ X+Y) (ht : U ≤ 2)
    (win : 2 + rate - (a+b+(R+rate*U)/2) ≤ B*(A/L) - W) :
    Scale.expectation D.law (Scale.value (lift (quoted L W d e a b R H X Y 0)) Q) ≤
      3807/1000 * A := by
  have hp : 0 < (e:ℝ) := by exact_mod_cast hd.trans_le he
  have hL : 0 < (L:ℝ) := by exact_mod_cast hl
  have hd' : 0 ≤ (d:ℝ) := by exact_mod_cast hd.le
  have he' : (d:ℝ) ≤ e := by exact_mod_cast he
  have hy' : 0 ≤ (Y:ℝ)/2 := div_nonneg (by exact_mod_cast hy) (by norm_num)
  refine (div_le_div_iff_of_pos_right hL).mp ?_
  rw [← expectation_div,mul_div_assoc]
  refine D.special (Φ := 1 - (X:ℝ)/2) (W := (W:ℝ)+(2-a-b)-R/2)
    hd' he' hp (Scale.mem_cuts hr) hy' _ ?_ ?_
  · intro s _ _
    rw [quoted_eq hl (hd.le.trans he) hr,Scale.excess,Rat.cast_zero]
    split
    · linarith
    · linarith only [show 0 ≤ (H:ℝ) by exact_mod_cast hh]
  have hq : 47/50*(d:ℝ)/e ≤ 47/50 :=
    (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left he' (by norm_num))
  have hm : max 0 (1 - (X:ℝ)/2 - Y/2) ≤ 1 - (U:ℝ)/2 := by
    refine max_le ?_ ?_
    · linarith only [show (U:ℝ) ≤ 2 by exact_mod_cast ht]
    · linarith only [show (U:ℝ) ≤ X+Y by exact_mod_cast hu]
  have cmp := mul_le_mul hq hm (le_max_left _ _) (by norm_num)
  unfold rate B at win
  have ok := (Rat.cast_le (K := ℝ)).mpr win
  push_cast at ok
  linarith only [ok,cmp]

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

theorem Action.cost_bound (p : Action x φ Y S T)
    (D : ShortLaw (Scale.cuts Q)) (hr : 1/outgoing φ T ∈ Q)
    (ht : Deletion.Block x Y S T) (h : System 0 (arcCost c) x Y π) :
    Scale.expectation D.law (Scale.value (lift p.lines) Q) ≤
      3807/1000 * (coverage (Deletion.residual Y S) p.H.start p.H.trail : ℝ) := by
  obtain ⟨hy,hz,hu⟩ := p.gives
  have hw := p.good
  unfold succeeds value score bonus at hw
  rw [restrict_coverage ht h p.H.path] at hw
  simp only [GenericDecision.lines,p.fixed,Table.armAt,hz]
  exact first_mean D p.pos p.dpos p.order hr (add_nonneg
    (p.m.W.low_range (p.m.G.r_range p.H.start)).1
    (p.m.W.low_range (p.m.G.t_range p.H.stop)).1) hy hu (min_le_left _ _) hw

end ATSP.Path.Short
