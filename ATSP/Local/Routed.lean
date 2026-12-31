/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Recipe
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The unscaled low-scale plans for all three routings -/

@[expose] public section
namespace ATSP.Local.Stock
open Finset Scale.Ports

variable {V : Type*} [Fintype V] {cap : Port V → ℚ} {τ d : ℚ}
    {s : Stock cap τ d} {k : Form} (J : Joint s k) (move : Bool)

def Joint.frame : Frame V where
  enter p := (τ-d)*s.Z p + d*s.A k p
  leave p := (τ-d)*s.Z p + d*s.B k p
  outside p := if move then d*s.H p else 0
  restore p := if move then d*s.T p else 0
  pairs p q := d * J.pair p q + (if move then 0 else d*s.H p*s.T q)

namespace Joint

theorem private_off (a : V × V) (q : Port V) : J.pair (true,true,a) q = 0 := by
  have ht : s.T (true,true,a) = 0 := (s.tails.nn _).eq_or_lt.elim Eq.symm fun h =>
    False.elim (Bool.noConfusion (s.sideT _ h).1)
  have he : s.R k (true,true,a) = 0 := by
    simp only [R,s.disjoint (true,true,a) rfl,ht,ite_self]
  exact le_antisymm ((single_le_sum (f := J.pair (true,true,a))
    (fun p _ => J.nn _ p) (mem_univ q)).trans_eq ((J.row _).trans he)) (J.nn _ _)

theorem pairs_nn (p q : Port V) : 0 ≤ (J.frame move).pairs p q := by
  apply add_nonneg (mul_nonneg s.amount.1 (J.nn p q))
  exact ite_nonneg le_rfl (mul_nonneg (mul_nonneg s.amount.1 (s.heads.nn p)) (s.tails.nn q))

theorem rows (p : Port V) : ∑ q, (J.frame move).pairs p q =
    d*s.R k p + if move then 0 else d*s.H p := by
  cases move <;> simp [frame,sum_add_distrib,← mul_sum,J.row,s.tails.total]

theorem cols (p : Port V) : ∑ q, (J.frame move).pairs q p =
    d*s.L k p + if move then 0 else d*s.T p := by
  cases move <;> simp [frame,sum_add_distrib,← sum_mul,← mul_sum,J.col,s.heads.total]

theorem head (p : Port V) : (J.frame move).head p = s.useAt p := by
  rw [Frame.head,J.rows]
  simp only [frame,A,R,useAt]
  split_ifs <;> ring

theorem tail (p : Port V) : (J.frame move).tail p = s.useAt p := by
  rw [Frame.tail,J.cols]
  simp only [frame,B,L,useAt]
  split_ifs <;> ring

theorem limit (p q : Port V) : (J.frame move).pairs p q ≤ τ := by
  have hd := s.amount.1
  apply le_trans (single_le_sum (f := (J.frame move).pairs p)
    (fun j _ => J.pairs_nn move p j) (mem_univ q))
  rw [J.rows]
  have h₁ := mul_le_of_le_one_right hd ((s.hR k).le p)
  split
  · exact (add_zero _).trans_le (h₁.trans s.amount.2)
  · rcases (s.heads.nn p).eq_or_lt with hz|pos
    · simpa only [← hz,mul_zero,add_zero] using h₁.trans s.amount.2
    have e := s.sideH p pos
    have ht : s.T p = 0 := (s.tails.nn _).eq_or_lt.elim Eq.symm fun h =>
      False.elim (Bool.noConfusion (e.1.symm.trans (s.sideT _ h).1))
    have hr : s.R k p = 0 := by simp [R,s.disjoint p e.2,ht]
    rw [hr,mul_zero,zero_add]
    exact (mul_le_of_le_one_right hd (s.heads.le p)).trans s.amount.2

theorem fits : (J.frame move).Fits cap τ := by
  obtain ⟨hd,hτ⟩ := s.amount
  have left (p : Port V) := mul_nonneg (sub_nonneg.mpr hτ) (s.upper.nn p)
  refine ⟨fun p => ⟨add_nonneg (left p) (mul_nonneg hd ((s.hA k).nn p)),
    add_nonneg (left p) (mul_nonneg hd ((s.hB k).nn p)),
    ite_nonneg (mul_nonneg hd (s.heads.nn p)) le_rfl,
    ite_nonneg (mul_nonneg hd (s.tails.nn p)) le_rfl⟩,
    J.pairs_nn move,J.limit move,fun p => (J.head move p).trans_le (s.space p),
    fun p => (J.head move p).trans (J.tail move p).symm,?_,?_,?_,?_⟩
  · simp [frame,sum_add_distrib,← mul_sum,s.upper.total,(s.hA k).total]
  · simp [frame,sum_add_distrib,← mul_sum,s.upper.total,(s.hB k).total]
  · cases move <;> simp [frame,← mul_sum,s.heads.total,s.tails.total]
  · cases move
    · simpa [frame] using hd.trans hτ
    · simpa [frame,← mul_sum,s.heads.total] using hτ

variable [DecidableEq V]

def plan : Plan cap τ := (J.frame move).compile (J.fits move)

theorem selected (p : Port V) : (J.plan move).selected p = s.useAt p :=
  ((J.frame move).arrive_eq p).trans (J.head move p)

theorem low : (J.plan move).Low := by
  apply Frame.low _ (J.fits move)
  · exact fun a => (J.head move _).trans (s.usedH a)
  · intro a
    have ht : s.T (true,true,a) = 0 := (s.tails.nn _).eq_or_lt.elim Eq.symm fun h =>
      False.elim (Bool.noConfusion (s.sideT _ h).1)
    simp [frame,A,s.disjoint (true,true,a) rfl,ht]
  · intro q h
    apply s.sideH
    cases move
    · simp [frame] at h
    · exact pos_of_mul_pos_right h s.amount.1
  · intro q h
    apply s.sideT
    cases move
    · simp [frame] at h
    · exact pos_of_mul_pos_right h s.amount.1
  · intro a q h
    cases move
    · simp only [frame,J.private_off,mul_zero,zero_add,Bool.false_eq_true,↓reduceIte] at h
      exact s.sideT q (pos_of_mul_pos_right h (mul_nonneg s.amount.1 (s.heads.nn _)))
    · simp [frame,J.private_off] at h

end Joint
end ATSP.Local.Stock
