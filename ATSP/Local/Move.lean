/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Available
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The three moved-walk choices on true arc labels -/

@[expose] public section
namespace ATSP.Local.GenericDecision
open Finset Prices Rank Scale.Ports ATSP.Certificate.Tour.Table

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} (a : GenericDecision x φ Y S T)
    {τ θ : ℚ}

theorem moving_plain (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) :
    a.Available τ θ (a.first.f + a.last.g) (D2.eval a.point) 0 := by
  let s := a.selected le half true (a.m.model.input a.y₀).top.toSelection
  refine ⟨s,.plain,s.product .plain,true,fun he => False.elim (he rfl),
    .inl ⟨by decide,fun _ hp => (embed_pos hp).1⟩,?_,?_,le_rfl⟩
  · exact (congrArg₂ (·+·) a.low_r_in a.low_t_out).symm.le
  · exact ((independent_eq _ _ _).trans a.D2_eq).symm.le

theorem moving_second (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) :
    a.Available τ θ (a.first.f + a.last.g) (Vw.eval a.point) 0 := by
  let s := a.selected le half false (a.m.model.output a.x₀).top.toSelection
  refine ⟨s,.second,s.product .second,true,?_,
    .inr ⟨by decide,fun _ hp => (embed_pos hp).1⟩,?_,?_,le_rfl⟩
  · exact fun _ q eq => ite_eq_right (fun h => Bool.noConfusion (h.1.symm.trans eq))
  · exact (congrArg₂ (·+·) a.low_r_in a.low_t_out).symm.le
  · exact ((independent_eq _ _ _).trans a.Vw_eq).symm.le

def conditionalStock (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) : Resources x φ T τ :=
  a.resources le true (a.m.W.lower_law.mixture a.m.model.conditional_law)
    (fun e => ((a.m.model.private_labels
      (a.m.mass_in.trans_le (a.order.trans le)) half).1.range e).2)

def dependent (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) :
    (a.conditionalStock le half).Joint .first where
  pair p q := a.tPorts p * embed true false (a.m.model.conditional p.2.2) q
  nn p q := mul_nonneg ((embed_law _ _ a.m.W.lower_law).nn p)
    ((embed_law _ _ (a.m.model.conditional_law _)).nn q)
  row p := by
    rw [← mul_sum,(embed_law _ _ (a.m.model.conditional_law _)).total,mul_one]
    rfl
  col q := by
    unfold tPorts
    rw [embed_sum]
    change (∑ e, a.m.W.lower e * embed true false (a.m.model.conditional e) q) =
      embed true false (mixture a.m.W.lower a.m.model.conditional) q
    by_cases h : q.1 = true ∧ q.2.1 = false <;> simp [embed,h,mixture]

theorem dependent_price (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) :
    Savings a.metric.D (a.dependent le half).pair = Vs.eval a.point := by
  let m := a.m.model
  refine Eq.trans ?_ (m.tail_average a.x₀ a.y₀)
  simp only [Savings,dependent,mul_assoc,← mul_sum,tPorts]
  rw [embed_sum]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : a.m.W.lower e = 0
  · simp [he]
  apply congrArg (a.m.W.lower e * ·)
  have heq : site a.H.start e.2 = a.m.W.loc e := a.lower_placed false e he
  refine Eq.trans ?_ (m.conditional_value a.x₀ a.y₀ e)
  simp only [metric,distance,heq]
  exact location_avg true false (m.conditional e) a.H.start a.m.R.loc
    (a.upper_placed true (m.back (a.m.W.loc e)).top.toSelection)
    (fun v => 1-a.m.G.length (a.m.W.loc e) v)

theorem moving_first (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) :
    a.Available τ θ (a.first.f + a.last.g) (Vs.eval a.point) 0 :=
  ⟨_,.first,a.dependent le half,true,
    fun _ _ eq => ite_eq_right (fun h => Bool.noConfusion (h.1.symm.trans eq)),
    .inl ⟨by decide,fun _ hp => (embed_pos hp).1⟩,
    (congrArg₂ (·+·) a.low_r_in a.low_t_out).symm.le,(a.dependent_price le half).symm.le,le_rfl⟩

end ATSP.Local.GenericDecision
