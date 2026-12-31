/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GatePrices
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Replacing distance bounds by exact costs

The two movable central charges must be compared together. Lowering
the combined arm bound saves its decrease times the unused swing
capacity. Thus the same local assignment still fits its budget.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Gate
open Finset Prices Deletion Rank ATSP.Path Scaled Local

variable {V : Type*} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {σ τ L W U : ℚ} {H : Node x Y}
    {edge : V → V → ℚ} {vs : List V}

variable {z : Data V} {d : V → V → ℚ} {m : Bool}
    {p : Plan (capacity x φ H.zone) τ}

theorem in_zone (q : Port V) (g : G V) (hq : 0 < p.arrive q g) : q.2.2.2 ∈ H.zone :=
  (capacity_loc q ((hq.trans_le (single_le_sum (f := p.arrive q)
    (fun j _ => p.arrive_nn q j) (mem_univ g))).trans_le (p.space q))).1

theorem out_zone (q : Port V) (g : G V) (hq : 0 < p.depart q g) : q.2.2.2 ∈ H.zone := by
  have pos := hq.trans_le (single_le_sum (f := p.depart q) (fun j _ => p.depart_nn q j)
    (mem_univ g))
  rw [← p.ports q] at pos
  exact (capacity_loc q (pos.trans_le (p.space q))).1

theorem positive {α : Type*} [Fintype α] {f : α → ℚ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra hn
  exact h.not_ge (sum_nonpos fun i _ => le_of_not_gt (fun hi => hn ⟨i,hi⟩))

theorem pair_zone (q r : Port V) (h : 0 < p.load (.inr (q,r))) :
    q.2.2.2 ∈ H.zone ∧ r.2.2.2 ∈ H.zone := by
  obtain ⟨a,ha⟩ := positive h
  rw [Plan.load,p.gates] at h
  obtain ⟨b,hb⟩ := positive h
  obtain rfl := p.fixed_in _ _ _ ha
  obtain rfl := p.fixed_out _ _ _ hb
  exact p.sites _ _ _ ha hb

theorem Valid.le_dist (h : Valid H z) (v : Venue H L W U d) (i : V) (hi : i ∈ H.zone)
    (j : V) (hj : j ∈ H.zone) : z.d i j ≤ L * d i j := by
  obtain ⟨l,r,le⟩ := v.travel i hi j hj
  exact (h.least _ _ _ r).trans le

theorem Valid.le_arms (h : Valid H z) (v : Venue H L W U d) : z.arms ≤ L*U := by
  obtain ⟨i,hi,j,hj,e⟩ := h.pair
  rw [← e]
  exact (add_le_add (h.le_dist v i hi _ H.route.start) (h.le_dist v _ H.route.stop j hj)).trans
    (v.arms i hi j hj)

theorem Valid.le_diam (h : Valid H z) (v : Venue H L W U d) : z.diam ≤ L := by
  obtain ⟨i,hi,j,hj,e⟩ := h.attains
  rw [← e]
  exact (h.le_dist v i hi j hj).trans (v.bounded i hi j hj)

theorem Valid.flat_le (h : Valid H z) (hs : 0 ≤ σ) (hd : Diameter x Y H.zone H.i H.j L)
    (p : Plan (capacity x φ H.zone) τ) :
    (menu z H.i H.j none).total p σ ≤ ((Rates.flat H.W L).tariff false 0).total p σ := by
  obtain ⟨i,hi,j,hj,e⟩ := h.attains
  obtain ⟨l,r,le⟩ := hd.bounded i hi j hj
  have hL : z.diam ≤ L := e ▸ (h.least _ _ _ r).trans le
  refine add_le_add le_rfl (sum_le_sum fun g _ => mul_le_mul_of_nonneg_right ?_
    (mul_nonneg hs (sum_nonneg fun q _ => p.arrive_nn q g)))
  rcases g with (_|b)|a
  · change z.cost + 2*z.diam ≤ H.W + 2*L
    linarith only [h.walk,hL]
  · exact hL
  · exact hL


theorem Valid.central_le (h : Valid H z) (v : Venue H L W U d) (hs : 0 ≤ σ)
    (p : Plan (capacity x φ H.zone) τ) (off : m = false → p.load (swing V) = 0) :
    (∑ g, (special z H.i H.j m).central g * (σ * p.load g)) ≤
      ∑ g, (rateAt H W L U d m).central g * (σ * p.load g) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply add_le_add
  · rw [Fintype.sum_option,Fintype.sum_bool,Fintype.sum_option,Fintype.sum_bool]
    have hn : 0 ≤ σ * p.load (swing V) :=
      mul_nonneg hs (sum_nonneg fun q _ => p.arrive_nn q _)
    have hlim : 0 ≤ σ * τ - σ * p.load (swing V) :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (p.limit _) hs)
    have core_eq : p.load (core V) = τ := p.compulsory
    have e := h.walk.trans v.walk
    cases m
    · simp only [special,rateAt,Rates.tariff,Rates.special,Bool.false_eq_true,↓reduceIte,
        ← show swing V = Sum.inl (some true) from rfl,off rfl,e,mul_zero,zero_mul,add_zero]
      exact le_rfl
    · simp only [special,rateAt,Rates.tariff,Rates.special,↓reduceIte,
        ← show core V = Sum.inl none from rfl,← show swing V = Sum.inl (some true) from rfl,
        core_eq,e,zero_mul,add_zero]
      linarith only [mul_le_mul_of_nonneg_right (h.le_diam v) hn,
        mul_le_mul_of_nonneg_right (h.le_arms v) hlim]
  · refine sum_le_sum fun ⟨q,r⟩ _ => ?_
    have hn : 0 ≤ p.load (.inr (q,r)) := sum_nonneg fun i _ => p.arrive_nn _ _
    rcases hn.eq_or_lt with he|hp
    · simp [← he]
    obtain ⟨hq,hr⟩ := pair_zone q r hp
    exact mul_le_mul_of_nonneg_right (h.le_dist v _ hq _ hr) (mul_nonneg hs hn)

theorem Valid.special_le (h : Valid H z) (v : Venue H L W U d) (hs : 0 ≤ σ)
    (p : Plan (capacity x φ H.zone) τ) (off : m = false → p.load (swing V) = 0) :
    (menu z H.i H.j (some m)).total p σ ≤ (rateAt H W L U d m).total p σ := by
  refine add_le_add (add_le_add ?_ ?_) (h.central_le v hs p off)
  · refine sum_le_sum fun q _ => sum_le_sum fun g _ => ?_
    rcases (p.arrive_nn q g).eq_or_lt with he|hp
    · simp [← he]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs hp.le)
    simp only [menu,special,rateAt,Rates.tariff,Rates.special]
    cases m <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
    all_goals first | exact h.le_dist v _ (in_zone q g hp) _ H.route.start | exact le_rfl
  · refine sum_le_sum fun q _ => sum_le_sum fun g _ => ?_
    rcases (p.depart_nn q g).eq_or_lt with he|hp
    · simp [← he]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs hp.le)
    simp only [menu,special,rateAt,Rates.tariff,Rates.special]
    cases m <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
    all_goals first | exact h.le_dist v _ H.route.stop _ (out_zone q g hp) | exact le_rfl

theorem Valid.cheaper {b : ℚ} (h : Valid H z) (hs : 0 ≤ σ) (u : Offer H φ σ τ b) :
    ∃ k : Option Bool, Empty u.p k ∧ (menu z H.i H.j k).total u.p σ ≤ b := by
  cases u with
  | mk p a sch cost =>
    cases sch with
    | flat hd =>
      exact ⟨none,by simp [Empty],(h.flat_le hs hd p).trans cost⟩
    | special m venue off =>
      have ho : m = false → p.load (swing V) = 0 := fun hm =>
        sum_eq_zero fun q _ => off hm q
      exact ⟨some m,fun he => ho (Option.some.inj he),(h.special_le venue hs p ho).trans cost⟩

end ATSP.Runtime.Gate
