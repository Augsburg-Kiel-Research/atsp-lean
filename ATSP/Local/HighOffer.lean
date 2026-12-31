/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Named
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # The compulsory gates of the two high cases -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled Scale.Ports ATSP.Certificate.Tour
open ATSP.Certificate.Tour.Table

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {τ σ L W : ℚ} {H : Node x Y}

omit [DecidableEq V] in
theorem upper_fits {τ : ℚ} (ht : τ ≤ 1/2) {z c : Amount V}
    (hz : Selection c (1/2) z) (e : V × V) : τ*(2*z e) ≤ c e := by
  have le := mul_le_mul_of_nonneg_right ht (hz.double.1.nn e)
  linarith only [le,(hz.range e).2]

theorem measured_high (m : Saving V) (hi : H.i = m.i) (hj : H.j = m.j)
    (hv : Venue H L W (m.I+m.O) m.D) (hl : 0 ≤ L)
    (nn : ∀ q, 0 ≤ capacity x φ H.zone q) (unit : σ*τ = 1) (ht : 0 ≤ τ)
    {z : Amount V} (hz : Probability z) (fit : ∀ e, τ*z e ≤ capacity x φ H.zone (false,true,e))
    {R : ℚ} (le : R ≤ m.r (embed false true z) + m.t (embed false true z)) :
    ∃ a : Offer H φ σ τ (L*(W+(m.I+m.O)-R)), a.p.Only false true := by
  let P := embed false true z
  have law : Probability P := embed_law _ _ hz
  have hs : Selection (fun e => capacity x φ H.zone (false,true,e)) τ (fun e => τ*z e) :=
    ⟨fun e => ⟨mul_nonneg ht (hz.nn e),fit e⟩,by rw [← mul_sum,hz.total,mul_one]⟩
  have eq : embed false true (fun e => τ*z e) = fun q => τ*P q := by
    funext q
    simp [P,embed]
  have sp := onlyPlan_only false true nn hs
  have sel := single_select false true nn hs
  rw [eq] at sel
  let p := (single (fun q => τ*P q)).compile (single_fit sel)
  have only : p.Only false true := by
    unfold onlyPlan at sp
    simpa only [eq] using sp
  have off : ∀ q, p.arrive q (swing V) = 0 := fun _ => rfl
  refine ⟨⟨p,_,.special false hv (fun _ => off),?_⟩,only⟩
  rw [rateAt,hi,hj]
  exact (m.single_bill P law sel W L unit).trans_le
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl le) hl)

namespace GenericDecision
variable (a : GenericDecision x φ Y S T)

include a in
theorem cap_nn (q : Local.Port V) : 0 ≤ capacity x φ T q := by
  rcases q with ⟨b,_|_,e⟩
  · rw [← a.upper_eq]
    exact (a.labels b).up_nn _
  · rw [← a.lower_eq]
    exact (a.labels b).lo_nn _

theorem reverse_choice (r : ArmChoice) :
    ∃ z, Selection a.m.R.up (1/2) z ∧
      armAt a.first a.last r ≤ a.metric.r (embed true false (fun e => 2*z e)) +
        a.metric.t (embed true false (fun e => 2*z e)) := by
  cases r
  · have hh := (a.m.model.input a.H.start).top.toSelection
    refine ⟨_,hh,?_⟩
    exact (a.high_r true hh).symm.trans_le (le_add_of_nonneg_right (a.t_nn true hh))
  · have hh := (a.m.model.back a.H.stop).top.toSelection
    refine ⟨_,hh,?_⟩
    exact (a.high_t true hh).symm.trans_le (le_add_of_nonneg_left (a.r_nn true hh))
  · have hh := (a.m.model.input a.y₀).top.toSelection
    refine ⟨_,hh,?_⟩
    rw [a.high_r true hh,a.high_t true hh]
    exact le_rfl

theorem direct_high {p : Node x Y} (hp : a.Direct p)
    (h : System 0 (arcCost c) x Y π) (ht : Block x Y S T)
    (unit : σ*τ = 1) (pos : 0 ≤ τ) (high : τ ≤ outgoing φ T) :
    ∃ z : Offer p φ σ τ (a.L*(a.cost+a.U-(a.first.k+a.last.g))), z.p.Only false true := by
  refine measured_high a.metric hp.2.1 hp.2.2.1 (a.direct_venue hp h ht) a.pos.le
    (by rw [hp.1]; exact a.cap_nn) unit pos a.m.W.lower_law ?_ ?_
  · intro e
    rw [hp.1,← a.lower_eq]
    have he := a.m.mass_out
    exact (proportional a.m.W.lo_nn a.m.W.mass_pos rfl pos (high.trans_eq he.symm)).range e |>.2
  · exact (congrArg₂ (· + ·) a.low_r_out a.low_t_out).symm.le

theorem back_high {p : Node (rev x) Y} (hp : a.Back p)
    (h : System 0 (arcCost c) x Y π) (ht : Block x Y S T) (hx : TourFeasible x)
    (hn : ∀ e, 0 ≤ φ e) (hu : ∀ e, φ e ≤ x e)
    (unit : σ*τ = 1) (pos : 0 ≤ τ) (half : τ ≤ 1/2) :
    ∃ z : Offer p (opposite x φ) σ τ (a.L*(a.cost+a.U-armAt a.first a.last a.r)),
      z.p.Only false true := by
  obtain ⟨z,hz,le⟩ := a.reverse_choice a.r
  have eq : a.U = a.metric.transpose.I + a.metric.transpose.O := add_comm _ _
  have hv := a.back_venue hp h ht hx
  rw [eq] at hv ⊢
  refine measured_high a.metric.transpose hp.2.1 hp.2.2.1 hv a.pos.le
    (capacity_nn (fun _ => sub_nonneg.mpr (hu _)) (fun _ => sub_le_self _ (hn _)) p.zone)
    unit pos hz.double.1 ?_ ?_
  · intro e
    rw [hp.1]
    change τ*(2*z e) ≤ capacity x φ T (true,false,e)
    rw [← a.upper_eq]
    exact upper_fits half hz e
  · have eq (f : V → ℚ) :
        avg (embed false true (fun e => 2*z e)) (fun q => f q.2.2.2) =
        avg (embed true false (fun e => 2*z e)) (fun q => f q.2.2.2) := by
      rw [embed_avg,embed_avg]
    rw [add_comm]
    exact le.trans_eq (congrArg₂ (· + ·)
      (eq (fun v => a.metric.I-a.metric.D v a.metric.i)).symm
      (eq (fun v => a.metric.O-a.metric.D a.metric.j v)).symm)

end GenericDecision
end ATSP.Local
