/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Offer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The complete ordinary low gate, including zero input mass -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled Scale.Ports

variable {V : Type*} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {τ σ L d : ℚ} {H : Node x Y}
    {cap : Port V → ℚ}

def stock (nn : ∀ q, 0 ≤ cap q) (b : Bool) {h t z : Amount V}
    (hh : Probability h) (ht : Probability t) (hz : Probability z)
    (all : ∀ a, d*h a = cap (true,true,a))
    (someT : ∀ a, d*t a ≤ cap (false,true,a))
    (someZ : ∀ a, τ*z a ≤ cap (b,false,a)) (hd : 0 ≤ d) (le : d ≤ τ) : Stock cap τ d where
  H := embed true true h
  T := embed false true t
  Z := embed b false z
  heads := embed_law _ _ hh
  tails := embed_law _ _ ht
  upper := embed_law _ _ hz
  sideH _ := embed_pos
  sideT _ := embed_pos
  sideZ _ hp := (embed_pos hp).2
  allH a := by simpa [embed] using all a
  someT a := by simpa [embed] using someT a
  someZ := by
    rintro ⟨c,l,a⟩
    by_cases eq : c = b ∧ l = false
    · obtain ⟨rfl,rfl⟩ := eq
      simpa [embed] using someZ a
    · simpa [embed,eq] using nn (c,l,a)
  amount := ⟨hd,le⟩

omit [DecidableEq V] in
theorem reserve_empty {p : Plan cap τ}
    (hp : p.Only true false) (hz : ∀ a, cap (true,true,a) = 0) : Reservation p true 0 := by
  have ha (q g) (hq : 0 < p.arrive q g) : q.1 = true ∧ q.2.1 = false :=
    hp.side q (hq.trans_le (single_le_sum (f := p.arrive q) (fun j _ => p.arrive_nn q j)
      (mem_univ g)))
  have hb (q g) (hq : 0 < p.depart q g) : g = .inl none := by
    have pos := hq.trans_le (single_le_sum (f := fun q => p.depart q g)
      (fun j _ => p.depart_nn j g) (mem_univ q))
    rw [← p.gates] at pos
    by_contra hn
    have eq : ∑ q, p.arrive q g = 0 := sum_eq_zero fun q _ =>
      (p.arrive_nn q g).eq_or_lt.elim Eq.symm fun h => False.elim (hn (hp.gate q g h))
    exact eq.not_gt pos
  have empty (a) : p.selected (true,true,a) = 0 :=
    le_antisymm ((p.space _).trans_eq (hz a)) (sum_nonneg (fun _ _ => p.arrive_nn _ _))
  refine ⟨⟨fun a => (empty a).trans (hz a).symm,?_,?_,?_⟩,
    .inl (fun q h => (ha q _ h).1),sum_eq_zero (fun a _ => empty a),
    fun _ g h => hp.gate _ g h,fun _ g h => hb _ g h⟩
  · intro a g h
    exact False.elim (Bool.noConfusion (show true = false from (ha _ g h).2))
  · intro q g he h
    rw [hp.gate _ _ h] at he
    simp [exterior] at he
  · intro q g he h
    rw [hb _ _ h] at he
    simp [exterior] at he

theorem ordinary_low (hx : TourFeasible x) (proper : H.zone ≠ univ)
    (hn : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (hτ : 0 < τ) (unit : σ*τ = 1) (half : τ ≤ 1/2)
    (hd : incoming φ H.zone ≤ outgoing φ H.zone) (low : outgoing φ H.zone ≤ τ)
    (diam : Diameter x Y H.zone H.i H.j L) :
    ∃ z : Offer H φ σ τ (H.W+2*L + σ*(2*incoming φ H.zone*L)),
      Reservation z.p true (incoming φ H.zone) := by
  let c := capacity x φ H.zone
  have nn := capacity_nn hn hu H.zone
  have hm : ∑ a, c (true,true,a) = incoming φ H.zone := lower_total _ _ _ true
  have hm' : ∑ a, c (false,true,a) = outgoing φ H.zone := lower_total _ _ _ false
  have le : τ ≤ ∑ a, c (true,false,a) := by
    have h := lower_upper hx H.block.inhabited proper true φ
    rw [← hm] at hd
    unfold c at hd ⊢
    linarith
  obtain ⟨z,hz,_⟩ := exists_best _ (fun _ => 0) (fun a => nn (true,false,a)) hτ le
  have nd : 0 ≤ incoming φ H.zone := (sum_nonneg fun a _ => nn (true,true,a)).trans_eq hm
  rcases nd.eq_or_lt with he|pos
  · rw [← he,mul_zero,zero_mul,mul_zero,add_zero]
    have hp := onlyPlan_only true false nn hz.toSelection
    refine ⟨⟨_,_,.flat diam,(hp.flat _ _ unit).le⟩,reserve_empty hp ?_⟩
    intro a
    exact le_antisymm ((single_le_sum (f := fun a => c (true,true,a))
      (fun j _ => nn _) (mem_univ a)).trans_eq (hm.trans he.symm)) (nn _)
  let h (a : V × V) := c (true,true,a)
  let t (a : V × V) := c (false,true,a)
  let s := stock nn true (normalize_probability (p := h) (fun a => nn _) pos hm)
    (normalize_probability (p := t) (fun a => nn _) (pos.trans_le hd) hm')
    (normalize_probability (fun a => (hz.range a).1) hτ hz.mass)
    (normalize_eq h pos.ne')
    (fun a => (proportional (q := t) (fun a => nn _) (pos.trans_le hd) hm' pos.le hd).range a |>.2)
    (fun a => (normalize_eq z hτ.ne' a).trans_le (hz.range a).2) pos.le (hd.trans low)
  exact stock_offer s unit diam (.inl ⟨by decide,fun _ hp => (embed_pos hp).1⟩)

end ATSP.Local
