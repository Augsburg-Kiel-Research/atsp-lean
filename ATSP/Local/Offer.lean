/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Covers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Local plans for stopped and ordinary nodes -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled Scale.Ports

variable {V : Type*} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {τ σ L d : ℚ} {H : Node x Y}

inductive Scheme (H : Node x Y) (p : Plan (capacity x φ H.zone) τ) : Tariff V → Prop
  | flat {L : ℚ} (diam : Diameter x Y H.zone H.i H.j L) :
      Scheme H p ((Rates.flat H.W L).tariff false 0)
  | special {L W U : ℚ} {dist : V → V → ℚ} (move : Bool)
      (venue : Venue H L W U dist) (off : move = false → ∀ q, p.arrive q (swing V) = 0) :
      Scheme H p (rateAt H W L U dist move)

structure Offer (H : Node x Y) (φ : Amount V) (σ τ limit : ℚ) where
  p : Plan (capacity x φ H.zone) τ
  a : Tariff V
  scheme : Scheme H p a
  cost : a.total p σ ≤ limit

theorem Offer.covers {C : ℚ} (z : Offer H φ σ τ C) : z.a.Covers z.p H := by
  cases z with
  | mk p a h _ =>
    cases h with
    | flat diam => exact flat_covers p diam
    | special move venue off => exact special_covers move p venue off

omit [DecidableEq V] in
theorem Plan.Only.flat {cap : Port V → ℚ} {p : Plan cap τ}
    {b l : Bool} (only : p.Only b l) (W L : ℚ) (unit : σ*τ = 1) :
    (Rates.flat W L).invoice p σ = W+2*L := by
  rw [Rates.invoice]
  have zero (g : G V) (hg : g ≠ core V) : p.load g = 0 := by
    refine sum_eq_zero fun q _ => ?_
    exact (p.arrive_nn q g).eq_or_lt.elim Eq.symm fun h => False.elim (hg (only.gate q g h))
  have eq : ∑ g, (Rates.flat W L).core g * (σ * p.load g) = W+2*L := by
    rw [sum_eq_single (core V)]
    · change (W+2*L)*(σ * ∑ q, p.arrive q (.inl none)) = W+2*L
      rw [p.compulsory,unit,mul_one]
    · intro g _ hg
      rw [zero g hg,mul_zero,mul_zero]
    · simp
  rw [eq]
  simp [Rates.flat]

theorem stopped_offer (hx : TourFeasible x) (proper : H.zone ≠ univ) (b : Bool)
    (reserve : Amount V) (hr : ∀ a, 0 ≤ reserve a) (hrx : ∀ a, reserve a ≤ x (if b then a else a.swap))
    (hm : ∑ a, reserve a ≤ 1 - τ) (hτ : 0 < τ) (unit : σ*τ = 1)
    (diam : Diameter x Y H.zone H.i H.j L) :
    ∃ z : Offer H 0 σ τ (H.W+2*L), z.p.Only b false ∧
      ∀ a, z.p.selected (b,false,a) ≤ x (if b then a else a.swap) - reserve a := by
  obtain ⟨p,hp,free⟩ := stopped_plan hx H.block.inhabited proper b reserve hr hrx hm hτ
  exact ⟨⟨p,_,.flat diam,(hp.flat _ _ unit).le⟩,hp,fun a => le_sub_iff_add_le.mpr (free a)⟩

theorem ordinary_high (hn : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (hτ : 0 < τ) (unit : σ*τ = 1) (high : τ ≤ outgoing φ H.zone)
    (diam : Diameter x Y H.zone H.i H.j L) :
    ∃ z : Offer H φ σ τ (H.W+2*L), z.p.Only false true := by
  have nn := capacity_nn hn hu H.zone
  have le : τ ≤ ∑ a, capacity x φ H.zone (false,true,a) := high.trans_eq
    (lower_total x φ H.zone false).symm
  obtain ⟨r,h,_⟩ := exists_best _ (fun _ => 0) (fun a => nn (false,true,a)) hτ le
  have hp := onlyPlan_only false true nn h.toSelection
  exact ⟨⟨_,_,.flat diam,(hp.flat _ _ unit).le⟩,hp⟩

theorem flat_low {cap : Port V → ℚ} (s : Stock cap τ d) (W L σ : ℚ) (unit : σ*τ = 1) :
    (Rates.flat W L).invoice ((s.product .plain).plan false) σ =
      W+2*L + σ*(2*d*L) := by
  let J := s.product .plain
  have hh : ∑ p, ∑ q, (J.frame false).pairs p q = d+d := by
    simp only [J.rows,Bool.false_eq_true,↓reduceIte,sum_add_distrib,← mul_sum,
      (s.hR .plain).total,s.heads.total,mul_one]
  rw [Stock.Joint.plan,Rates.flat_eq,hh,unit]
  simp only [Stock.Joint.frame,Bool.false_eq_true,↓reduceIte,sum_const_zero]
  ring

theorem stock_offer (s : Stock (capacity x φ H.zone) τ d)
    (unit : σ*τ = 1) (diam : Diameter x Y H.zone H.i H.j L) (align : s.Aligned .plain) :
    ∃ z : Offer H φ σ τ (H.W+2*L + σ*(2*d*L)), Reservation z.p true d := by
  refine ⟨⟨_,_,.flat diam,(flat_low s _ _ _ unit).le⟩,?_⟩
  exact (s.product .plain).reserve false (fun h => False.elim (h rfl)) align

end ATSP.Local
