/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Physical
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common refinement of the arc labels

Use the union of the finitely many requested cut positions. One portion
for each pair of an original arc and a cut position suffices. The last
position on a portion is included. This avoids both a product of the
numbers of choices and an enumeration of a common denominator. -/

@[expose] public section
noncomputable section
namespace ATSP.Network.Portions
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {x : Amount V}
    {C : Finset ℚ} {t : ℚ}

def lower (C : Finset ℚ) (t : ℚ) : Finset ℚ := insert 0 (C.filter (· < t))
def prev (C : Finset ℚ) (t : ℚ) := (lower C t).max' ⟨0,mem_insert_self _ _⟩
def delta (C : Finset ℚ) (t : ℚ) := max 0 (t - prev C t)

theorem prev_nn (C : Finset ℚ) (t : ℚ) : 0 ≤ prev C t :=
  le_max' _ _ (mem_insert_self _ _)

theorem prev_mem (hc : 0 ∈ C) (t : ℚ) : prev C t ∈ C := by
  have hm : prev C t ∈ lower C t := max'_mem _ _
  rcases mem_insert.mp hm with he|hf
  · exact he.symm ▸ hc
  · exact (mem_filter.mp hf).1

theorem prev_lt (C : Finset ℚ) (ht : 0 < t) : prev C t < t := by
  have hm : prev C t ∈ lower C t := max'_mem _ _
  rcases mem_insert.mp hm with he|hf
  · exact he.trans_lt ht
  · exact (mem_filter.mp hf).2

theorem sum_delta {t : ℚ} (hc : 0 ∈ C) (ht : t ∈ C) (hn : 0 ≤ t) :
    ∑ i ∈ C with i ≤ t, delta C i = t := by
  rcases hn.eq_or_lt with rfl|hp
  · refine sum_eq_zero fun i hi => ?_
    exact max_eq_left (sub_nonpos.mpr ((mem_filter.mp hi).2.trans (prev_nn _ _)))
  have he : C.filter (· ≤ t) = insert t (C.filter (· ≤ prev C t)) := by
    ext i
    rw [mem_insert,mem_filter,mem_filter]
    constructor
    · rintro ⟨hi,h⟩
      rcases h.eq_or_lt with rfl|hl
      · exact .inl rfl
      · exact .inr ⟨hi,le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hi,hl⟩))⟩
    · rintro (rfl|⟨hi,h⟩)
      · exact ⟨ht,le_rfl⟩
      · exact ⟨hi,h.trans (prev_lt C hp).le⟩
  have hnot : t ∉ C.filter (· ≤ prev C t) := fun h =>
    (prev_lt C hp).not_ge (mem_filter.mp h).2
  have decrease : (C.filter (· ≤ prev C t)).card < (C.filter (· ≤ t)).card := by
    rw [he,card_insert_of_notMem hnot]
    exact Nat.lt_succ_self _
  rw [he,sum_insert hnot,sum_delta hc (prev_mem hc t) (prev_nn _ _),delta,
    max_eq_right (sub_nonneg.mpr (prev_lt C hp).le), sub_add_cancel]
termination_by (C.filter (· ≤ t)).card

abbrev Packet (V : Type*) (C : Finset ℚ) := (V × V) × C

def portion (C : Finset ℚ) (x : Amount V) (a : Packet V C) : ℚ :=
  if a.2.val ≤ x a.1 then delta C a.2.val else 0

omit [Fintype V] [DecidableEq V] in
theorem portion_nn (C : Finset ℚ) (x : Amount V) (a : Packet V C) :
    0 ≤ portion C x a := by
  unfold portion delta
  split
  · exact le_max_left _ _
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
theorem active {a : Packet V C} (h : 0 < portion C x a) :
    0 < a.2.val ∧ a.2.val ≤ x a.1 := by
  unfold portion delta at h
  split at h
  · rename_i he
    have := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    exact ⟨by linarith [prev_nn C a.2.val], he⟩
  · exact (lt_irrefl _ h).elim

omit [Fintype V] [DecidableEq V] in
theorem packet_prefix (hc : 0 ∈ C) (ht : t ∈ C) (hn : 0 ≤ t) {e : V × V}
    (hu : t ≤ x e) : ∑ i : C, (if i.val ≤ t then portion C x (e,i) else 0) = t := by
  conv => rhs; rw [← sum_delta hc ht hn]
  conv => rhs; rw [sum_filter]
  rw [← Finset.sum_attach C (fun i => if i ≤ t then delta C i else 0)]
  apply sum_congr (show (univ : Finset C) = C.attach by simp)
  intro i _
  by_cases hi : i.val ≤ t
  · simp [portion,hi,hi.trans hu]
  · simp [hi]

omit [Fintype V] [DecidableEq V] in
theorem total (hc : 0 ∈ C) (hx : ∀ a, 0 ≤ x a) (hm : ∀ a, x a ∈ C)
    (e : V × V) : ∑ i : C, portion C x (e,i) = x e := by
  refine Eq.trans ?_ (packet_prefix hc (hm e) (hx e) le_rfl)
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ x e <;> simp [portion,hi]

omit [DecidableEq V] in
theorem aggregate (hc : 0 ∈ C) (hx : ∀ a, 0 ≤ x a) (hm : ∀ a, x a ∈ C)
    (w : V × V → ℚ) (k : ℚ) :
    ∑ a : Packet V C, k * portion C x a * w a.1 = ∑ e, k * x e * w e := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  change (∑ i : C, k * portion C x (e,i) * w e) = _
  rw [← sum_mul,← mul_sum,total hc hx hm]

theorem conserved (hc : 0 ∈ C) (hx : TourFeasible x) (hm : ∀ a, x a ∈ C) (k : ℚ) :
    Circulation (fun a : Packet V C => a.1) (fun a => k * portion C x a) := by
  intro π
  rw [net,aggregate hc hx.nonneg hm (fun e => π e.1 - π e.2)]
  simp only [Fintype.sum_prod_type,mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => k * x (i,j) * π j)]
  apply sub_eq_zero.mpr
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← sum_mul,← mul_sum,← mul_sum,sub_eq_zero.mp (hx.balance i)]

end ATSP.Network.Portions
