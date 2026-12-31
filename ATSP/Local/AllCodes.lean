/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Move
import Mathlib.Tactic.Linarith

/-! # The eleven explicit charges of Table 2 -/

@[expose] public section
namespace ATSP.Local.GenericDecision
open Finset Prices Rank Scale.Ports ATSP.Certificate.Tour.Table

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} (a : GenericDecision x φ Y S T)
    {τ θ : ℚ}

theorem codes (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) (ht : θ ≤ 1) (k : Code) :
    a.Available τ θ (outside a.point a.first a.last k) (inside a.point k)
      (yAt a.first a.last k + θ*bonus a.first a.last k + (1-θ)*zAt a.first a.last k) := by
  have hp := (a.m.model.input a.H.start).top.toSelection
  have hq := (a.m.model.output a.H.stop).top.toSelection
  have hz := (a.m.model.input a.y₀).top.toSelection
  have hw := (a.m.model.output a.x₀).top.toSelection
  cases k <;> simp only [outside,inside,yAt,bonus,zAt,mul_zero,add_zero]
  · exact a.ordinary le half true hp ((a.high_r true hp).symm.trans_le
      (le_add_of_nonneg_right (a.t_nn true hp)))
  · exact a.ordinary le half false hq ((a.high_t false hq).symm.trans_le
      (le_add_of_nonneg_left (a.r_nn false hq)))
  · exact a.ordinary le half true hz
      (add_le_add (a.high_r true hz).symm.le (a.high_t true hz).symm.le)
  · exact a.ordinary le half false hw
      (add_le_add (a.high_r false hw).symm.le (a.high_t false hw).symm.le)
  · refine a.first_route le half hp (a.tb_le (embed_law _ _ hp.double.1)) ?_
    exact (add_le_add_left (a.high_r true hp).symm.le _).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht) (a.t_nn true hp)))
  · refine a.second_route le half hq (a.ua_le (embed_law _ _ hq.double.1)) ?_
    exact (add_le_add_left (a.high_t false hq).symm.le _).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht) (a.r_nn false hq)))
  · refine a.first_route le half hz a.Vz_eq.symm.le ?_
    unfold double
    rw [a.high_r true hz,a.high_t true hz]
    exact le_rfl
  · refine a.second_route le half hw a.Vw_eq.symm.le ?_
    unfold double
    rw [a.high_t false hw,a.high_r false hw]
    exact le_rfl
  · exact a.moving_plain le half
  · exact a.moving_first le half
  · exact a.moving_second le half

def column (θ : ℚ) (k : Code) :=
  a.L*(a.cost+a.U + θ*(2-outside a.point a.first a.last k-inside a.point k) -
    (yAt a.first a.last k + θ*bonus a.first a.last k + (1-θ)*zAt a.first a.last k))

theorem column_eq (θ : ℚ) (k : Code) :
    a.column θ k =
      a.L*(a.cost + (2-a.first.a-a.last.b)-yAt a.first a.last k-zAt a.first a.last k) +
      a.L*θ*(2-xAt a.point a.first a.last k+zAt a.first a.last k) := by
  rw [column,a.U_eq,x_parts]
  ring

open Deletion Scaled in
theorem direct_low {p : Node x Y} (hp : a.Direct p)
    {π : V → ℚ} {c : DirectedMetric V} (h : System 0 (arcCost c) x Y π)
    (ht : Block x Y S T) {σ : ℚ} (hs : 0 ≤ σ) (unit : σ*τ = 1)
    (le : outgoing φ T ≤ τ) (half : τ ≤ 1/2) :
    ∃ z : Offer p φ σ τ (a.column (σ*incoming φ T) a.k),
      ∃ b, Reservation z.p b (incoming φ T) := by
  have eq := hp.1
  subst T
  have hn := mul_nonneg hs a.dpos.le
  have hu := (mul_le_mul_of_nonneg_left (a.order.trans le) hs).trans_eq unit
  obtain ⟨s,k,J,m,compat,align,out,priv,pay⟩ := a.codes le half hu a.k
  have off : m = false → ∀ q, (J.plan m).arrive q (swing V) = 0 := by
    rintro rfl q
    rfl
  refine ⟨⟨J.plan m,_,.special m (a.direct_venue hp h ht) off,?_⟩,
    _,J.reserve m compat align⟩
  rw [rateAt,hp.2.1,hp.2.2.1]
  refine (a.metric.joint_bill J m a.cost a.L unit).trans_le ?_
  unfold column U
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_le_sub le_rfl out) priv) hn) _) pay) a.pos.le

end ATSP.Local.GenericDecision
