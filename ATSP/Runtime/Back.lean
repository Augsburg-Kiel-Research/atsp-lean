/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactPricing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A capacity bound independent of cost magnitudes

Only arcs carrying more than one unit can be lowered. Every cut using
one of them still receives at least one unit. If an arc is too large,
the vertices reachable from its head by such arcs must include its tail.
Cancel around the resulting cycle up to the first value of one. This
strictly decreases the number of large arcs, including for zero costs.
-/

@[expose] public section
namespace ATSP.Runtime.Capacity
open Finset Prices Relation Subtree

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset V}
    {x y : Amount V} {b : V → ℚ} {S : Finset V} {i j : V}

theorem arc_le (hn : 0 ≤ x) (hi : i ∉ S) (hj : j ∈ S) :
    x (i,j) ≤ incoming x S :=
  (single_le_sum (f := fun k => x (k,j)) (fun _ _ => hn _)
    (mem_sdiff.mpr ⟨mem_univ i,hi⟩)).trans
      (single_le_sum (f := fun j => ∑ k ∈ univ \ S, x (k,j))
        (fun _ _ => sum_nonneg fun _ _ => hn _) hj)

theorem cuts (hn : 0 ≤ y) (hc : 1 ≤ incoming x S)
    (h : ∀ a, y a = x a ∨ 1 ≤ y a) : 1 ≤ incoming y S := by
  by_cases hh : ∃ i ∉ S, ∃ j ∈ S, 1 ≤ y (i,j)
  · obtain ⟨i,hi,j,hj,he⟩ := hh
    exact he.trans (arc_le hn hi hj)
  refine hc.trans_eq (sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_)
  exact ((h (i,j)).resolve_right fun he => hh ⟨i,(mem_sdiff.mp hi).2,j,hj,he⟩).symm

def extra (x : Amount V) : Amount V := fun a => x a - 1
def large (x : Amount V) : Finset (V × V) := univ.filter fun a => 1 < x a
def cap (n : ℕ) := n*n+n

omit [DecidableEq V] in
theorem large_iff {a : V × V} : a ∈ large x ↔ 1 < x a := by simp [large]

theorem back (h : Feasible B b x) (hb : ∀ v, -1 ≤ b v)
    (hh : (cap (Fintype.card V) : ℚ) < x (i,j)) :
    ReflTransGen (edge (extra x) univ) j i := by
  classical
  let S := univ.filter fun k => ReflTransGen (edge (extra x) univ) j k
  by_contra hn
  have hi : i ∉ S := fun hi => hn (mem_filter.mp hi).2
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,.refl⟩
  have hcut := hh.trans_le (arc_le h.nonneg hi hj)
  have he (v : V) (hv : v ∈ S) (w : V) (hw : w ∈ univ \ S) : x (v,w) ≤ 1 := by
    by_contra! hbig
    apply (mem_sdiff.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.tail
      ⟨mem_univ _,mem_univ _,sub_pos.mpr hbig⟩⟩
  have ho : outgoing x S ≤ (Fintype.card V : ℚ) * Fintype.card V := by
    refine (sum_le_sum (fun v hv => sum_le_sum (he v hv))).trans ?_
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact mul_le_mul (by exact_mod_cast card_le_univ S)
      (by exact_mod_cast card_le_univ (univ \ S)) (by simp) (by simp)
  have hd : -(Fintype.card V : ℚ) ≤ outgoing x S - incoming x S := by
    rw [← sum_div]
    refine le_trans ?_ (sum_le_sum fun v (_ : v ∈ S) => (hb v).trans_eq (h.balance v).symm)
    simpa using (neg_le_neg (show (S.card : ℚ) ≤ Fintype.card V by exact_mod_cast card_le_univ S))
  simp only [cap,Nat.cast_add,Nat.cast_mul] at hcut
  linarith only [hcut,ho,hd]

end ATSP.Runtime.Capacity
