/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Back
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing oversized cycles without losing cut feasibility -/

@[expose] public section
namespace ATSP.Runtime.Capacity
open Finset Prices Relation Subtree

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset V}
    {x y : Amount V} {b : V → ℚ} {S : Finset V} {i j : V}

theorem lower (h : Feasible B b x) (hb : ∀ v, -1 ≤ b v)
    (hh : (cap (Fintype.card V) : ℚ) < x (i,j)) :
    ∃ y, Feasible B b y ∧ y ≤ x ∧ large y ⊂ large x := by
  obtain ⟨p,hp⟩ := trace (back h hb hh)
  have he : edge (extra x) univ i j := by
    refine ⟨mem_univ _,mem_univ _,sub_pos.mpr (lt_of_le_of_lt ?_ hh)⟩
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast (show 1 ≤ cap (Fintype.card V) by unfold cap; omega)
  let q := p + Pi.single (i,j) 1
  have hq : Trace univ (extra x) j j q := hp.extend he
  let A := univ.filter fun a => 0 < q a
  have ha : (i,j) ∈ A := mem_filter.mpr ⟨mem_univ _, by
    simpa [q] using add_pos_of_nonneg_of_pos (hp.nn (i,j)) zero_lt_one⟩
  let ratio (a) := (x a - 1) / q a
  obtain ⟨e,he',hm⟩ := exists_min_image A ratio ⟨_,ha⟩
  have pe : 0 < q e := (mem_filter.mp he').2
  have big (a) (ha : 0 < q a) : 1 < x a := sub_pos.mp (hq.along a ha).2.2
  have pos : 0 < ratio e := div_pos (sub_pos.mpr (big _ pe)) pe
  let y : Amount V := fun a => x a - ratio e * q a
  have yx : y ≤ x := fun a => sub_le_self _ (mul_nonneg pos.le (hq.nn a))
  have ok (a) : y a = x a ∨ 1 ≤ y a := by
    rcases (hq.nn a).eq_or_lt with hz|hz
    · exact .inl (by simp [y,← hz])
    · right
      exact le_sub_comm.mp ((le_div_iff₀ hz).mp (hm a (mem_filter.mpr ⟨mem_univ _,hz⟩)))
  have yn : 0 ≤ y := by
    intro a
    rcases ok a with eq|ge
    · exact (h.nonneg a).trans_eq eq.symm
    · exact zero_le_one.trans ge
  refine ⟨y,⟨yn,fun v => ?_,fun S => cuts yn (h.cut S) ok⟩,yx,?_,?_⟩
  · have eq : div y v = div x v - ratio e * div q v := by
      simp only [div,y,sum_sub_distrib,← mul_sum]
      ring
    rw [eq,hq.net,sub_self,mul_zero,sub_zero,h.balance]
  · exact fun a ha => large_iff.mpr ((large_iff.mp ha).trans_le (yx a))
  · intro hn
    have hl := large_iff.mp (hn (large_iff.mpr (big e pe)))
    simp only [y,ratio,div_mul_cancel₀ _ pe.ne'] at hl
    linarith

theorem bounded {x : Amount V} (h : Feasible B b x) (hb : ∀ v, -1 ≤ b v) :
    ∃ y, Feasible B b y ∧ y ≤ x ∧ ∀ a, y a ≤ (cap (Fintype.card V) : ℚ) := by
  by_cases hh : ∀ a, x a ≤ (cap (Fintype.card V) : ℚ)
  · exact ⟨x,h,le_rfl,hh⟩
  push Not at hh
  obtain ⟨⟨i,j⟩,hij⟩ := hh
  obtain ⟨y,hy,le,lt⟩ := lower h hb hij
  obtain ⟨z,hz,zy,hb'⟩ := bounded hy hb
  exact ⟨z,hz,zy.trans le,hb'⟩
termination_by (large x).card
decreasing_by exact card_lt_card lt

end ATSP.Runtime.Capacity
