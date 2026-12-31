/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.HighOffer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Available low-gate deductions at a fixed scaled amount -/

@[expose] public section
namespace ATSP.Local.GenericDecision
open Finset Prices Rank Scale.Ports ATSP.Certificate.Tour.Table

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} (a : GenericDecision x φ Y S T)
    {τ θ : ℚ} {z : Amount V} {out priv pay : ℚ}

abbrev Resources (x φ : Amount V) (T : Finset V) (τ : ℚ) :=
  Stock (capacity x φ T) τ (incoming φ T)

def Available (τ θ out priv pay : ℚ) : Prop :=
  ∃ (s : Resources x φ T τ) (k : Form) (J : s.Joint k) (move : Bool),
    s.Compatible k ∧ s.Aligned k ∧
    out ≤ a.metric.outside s move ∧ priv ≤ Savings a.metric.D J.pair ∧
    pay ≤ if move then 0 else a.metric.compulsory s k θ

def resources (le : outgoing φ T ≤ τ) (b : Bool) (hz : Probability z)
    (fit : ∀ e, τ*z e ≤ (a.labels b).up e) : Resources x φ T τ :=
  stock a.cap_nn b a.m.R.lower_law a.m.W.lower_law hz
    (fun e => by
      rw [← a.m.mass_in,← a.lower_eq]
      exact normalize_eq a.m.R.lo a.m.R.mass_pos.ne' e)
    (fun e => by
      rw [← a.lower_eq]
      exact (proportional a.m.W.lo_nn a.m.W.mass_pos rfl a.dpos.le
        (a.order.trans_eq a.m.mass_out.symm)).range e |>.2)
    (fun e => (fit e).trans_eq (a.upper_eq _ _))
    a.dpos.le (a.order.trans le)

def selected (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) (b : Bool)
    (hz : Selection (a.labels b).up (1/2) z) : Resources x φ T τ :=
  a.resources le b hz.double.1 (upper_fits half hz)

abbrev double (b : Bool) (z : Amount V) := embed b false (fun e => 2*z e)

theorem ordinary (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) (b : Bool)
    (hz : Selection (a.labels b).up (1/2) z)
    (won : pay ≤ a.metric.r (double b z) + a.metric.t (double b z)) :
    a.Available τ θ (D1.eval a.point) (D2.eval a.point) pay := by
  let s := a.selected le half b hz
  refine ⟨s,.plain,s.product .plain,false,fun he => False.elim (he rfl),?_,
    a.D1_eq.symm.le,?_,?_⟩
  · have hh (q) (hp : 0 < s.Z q) : q.1 = b := (embed_pos hp).1
    cases b
    · exact .inr ⟨by decide,hh⟩
    · exact .inl ⟨by decide,hh⟩
  · exact (independent_eq a.metric.D a.tPorts a.hPorts).trans a.D2_eq |>.symm.le
  · have he : a.metric.compulsory s .plain θ = a.metric.r s.Z + a.metric.t s.Z := by
      change (1-θ)*(a.metric.r s.Z + a.metric.t s.Z) + θ*(a.metric.r s.Z + a.metric.t s.Z) = _
      ring
    exact won.trans_eq he.symm

theorem first_route (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2)
    (hz : Selection a.m.R.up (1/2) z)
    (back : priv ≤ independentSaving a.metric.D a.tPorts (double true z))
    (won : pay ≤ a.metric.r (double true z) + θ*a.last.l + (1-θ)*a.metric.t (double true z)) :
    a.Available τ θ (D1.eval a.point) priv pay := by
  let s := a.selected le half true hz
  refine ⟨s,.first,s.product .first,false,?_,?_,a.D1_eq.symm.le,?_,?_⟩
  · exact fun _ q eq => ite_eq_right (fun h => Bool.noConfusion (h.1.symm.trans eq))
  · exact .inl ⟨by decide,fun q hp => (embed_pos hp).1⟩
  · exact back.trans_eq (independent_eq _ _ _).symm
  · change pay ≤ a.metric.compulsory s .first θ
    refine won.trans_eq ?_
    change a.metric.r s.Z + θ*a.last.l + (1-θ)*a.metric.t s.Z =
      (1-θ)*(a.metric.r s.Z + a.metric.t s.Z) + θ*(a.metric.r s.Z + a.metric.t a.hPorts)
    rw [a.low_t_in]
    ring

theorem second_route (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2)
    (hz : Selection a.m.W.up (1/2) z)
    (back : priv ≤ independentSaving a.metric.D (double false z) a.hPorts)
    (won : pay ≤ a.metric.t (double false z) + θ*a.first.k + (1-θ)*a.metric.r (double false z)) :
    a.Available τ θ (D1.eval a.point) priv pay := by
  let s := a.selected le half false hz
  refine ⟨s,.second,s.product .second,false,?_,?_,a.D1_eq.symm.le,?_,?_⟩
  · exact fun _ q eq => ite_eq_right (fun h => Bool.noConfusion (h.1.symm.trans eq))
  · exact .inr ⟨by decide,fun q hp => (embed_pos hp).1⟩
  · exact back.trans_eq (independent_eq _ _ _).symm
  · change pay ≤ a.metric.compulsory s .second θ
    refine won.trans_eq ?_
    change a.metric.t s.Z + θ*a.first.k + (1-θ)*a.metric.r s.Z =
      (1-θ)*(a.metric.r s.Z + a.metric.t s.Z) + θ*(a.metric.r a.tPorts + a.metric.t s.Z)
    rw [a.low_r_out]
    ring

end ATSP.Local.GenericDecision
