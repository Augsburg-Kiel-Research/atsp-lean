/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Symmetric half-tolls, potentials and coverage

The LP potential π has the sign convention for outflow minus inflow.
The half-toll potential used on paths is the half-price at the vertex
minus π. On the terminals its half-price term vanishes.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [DecidableEq V] {B : Finset V} {s t : V} {x : Amount V}
variable {S D : Finset V} {l : List V}

def hit (S : Finset V) (s : V) (l : List V) : ℚ :=
  if Disjoint (s :: l).toFinset S then 0 else 1

theorem hit_nonneg (S : Finset V) (s : V) (l : List V) : 0 ≤ hit S s l := by
  unfold hit
  split <;> simp

theorem hit_le (S : Finset V) (s : V) (l : List V) : hit S s l ≤ 1 := by
  unfold hit
  split <;> simp

theorem hit_of_disjoint (h : Route x D s t l) (hd : Disjoint D S) : hit S s l = 0 :=
  ite_eq_left (disjoint_left.mpr fun _ hi => disjoint_left.mp hd (h.stays _ (List.mem_toFinset.mp hi)))

private theorem hit_le_entries (S : Finset V) (s : V) (l : List V) :
    hit S s l ≤ (if s ∈ S then 1 else 0) + entries S s l := by
  induction l generalizing s with
  | nil =>
    by_cases h : s ∈ S <;> simp [hit,h,entries,Network.charge]
  | cons i l ih =>
    by_cases hs : s ∈ S
    · rw [ite_eq_left hs]
      exact (hit_le _ _ _).trans (le_add_of_nonneg_right (entries_nonneg _ _ _))
    have he : hit S s (i :: l) = hit S i l := by simp [hit,disjoint_insert_left,hs]
    rw [he,entries_cons]
    simpa only [enters,hs,not_false_eq_true,and_true,ite_false,zero_add] using ih i

theorem hit_eq (h : Once S s l) :
    hit S s l = (if s ∈ S then 1 else 0) + entries S s l := by
  refine le_antisymm (hit_le_entries _ _ _) ?_
  by_cases hd : Disjoint (s :: l).toFinset S
  · have hh (i : V) (hi : i ∈ s :: l) : i ∉ S :=
      disjoint_left.mp hd (List.mem_toFinset.mpr hi)
    have hz : entries S s l = 0 := by
      clear h hd
      induction l generalizing s with
      | nil => rfl
      | cons i l ih =>
        rw [entries_cons,ih (fun _ hi => hh _ (List.mem_cons_of_mem _ hi))]
        simp [enters,hh i (by simp)]
    rw [hit,ite_eq_left hd,hz,ite_eq_right (hh s List.mem_cons_self),zero_add]
  · unfold Once at h
    rw [hit,ite_eq_right hd]
    by_cases hs : s ∈ S <;> simp only [hs,ite_true,ite_false] at h ⊢ <;> linarith

variable [Fintype V] {Y : Shore B → ℚ}

def halfPrice (Y : Shore B → ℚ) (u : V) : ℚ :=
  ∑ S, if u ∈ S.val then Y S / 2 else 0

def toll (Y : Shore B → ℚ) (u v : V) : ℚ :=
  ∑ S, Y S * (enters S.val (u,v) + enters S.val (v,u)) / 2

def coverage (Y : Shore B → ℚ) (s : V) (l : List V) : ℚ :=
  ∑ S, Y S * hit S.val s l

def potential (Y : Shore B → ℚ) (π : V → ℚ) (v : V) := halfPrice Y v - π v

theorem halfPrice_zero (Y : Shore B → ℚ) {i : V} (hi : i ∈ B) : halfPrice Y i = 0 := by
  exact sum_eq_zero fun S _ => ite_eq_right (fun hs => disjoint_left.mp S.property.2 hs hi)

theorem toll_nonneg (hy : ∀ S, 0 ≤ Y S) (i j : V) : 0 ≤ toll Y i j := by
  refine sum_nonneg fun S _ => div_nonneg (mul_nonneg (hy S) ?_) (by decide)
  unfold enters
  split_ifs <;> simp

theorem toll_symmetric (Y : Shore B → ℚ) (i j : V) : toll Y i j = toll Y j i := by
  refine sum_congr rfl fun S _ => ?_
  rw [add_comm]

theorem toll_eq (Y : Shore B → ℚ) (i j : V) :
    toll Y i j + halfPrice Y j - halfPrice Y i = ∑ S, Y S * enters S.val (i,j) := by
  rw [toll,halfPrice,halfPrice,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val <;> simp [enters,hi,hj]

theorem arc_cost {b : V → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    (H : System b (arcCost c) x Y π) {i j : V} (h : 0 < x (i,j)) :
    c.cost i j = toll Y i j + potential Y π j - potential Y π i := by
  have he := H.cost _ h
  change (∑ S, Y S * enters S.val (i,j)) + (π i - π j) = c.cost i j at he
  rw [← toll_eq] at he
  unfold potential
  linarith

theorem walk_cost {b : V → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    (H : System b (arcCost c) x Y π) (h : SupportWalk x s t l) :
    Network.charge c.cost s l =
      Network.charge (toll Y) s l + potential Y π t - potential Y π s := by
  induction l generalizing s with
  | nil =>
    have e : s = t := h.2
    simp [e,Network.charge]
  | cons i l ih =>
    have h' : SupportWalk x i t l := ⟨h.1.tail,h.2⟩
    rw [Network.charge,Network.charge,arc_cost H h.1.rel,ih h']
    ring

theorem toll_entries (Y : Shore B → ℚ) (h : SupportWalk x s t l) :
    Network.charge (toll Y) s l + halfPrice Y t - halfPrice Y s =
      ∑ S, Y S * entries S.val s l := by
  induction l generalizing s with
  | nil =>
    have he : s = t := h.2
    simp [he,Network.charge,entries]
  | cons i l ih =>
    have h' : SupportWalk x i t l := ⟨h.1.tail,h.2⟩
    simp only [entries_cons,mul_add,sum_add_distrib]
    rw [Network.charge,← toll_eq Y s i,← ih h']
    ring

/-- An interval walk collects the whole price of each touched shore. -/
theorem coverage_eq (Y : Shore B → ℚ) (h : SupportWalk x s t l)
    (once : ∀ S, 0 < Y S → Once S.val s l) (hn : ∀ S, 0 ≤ Y S) :
    coverage Y s l = Network.charge (toll Y) s l + halfPrice Y s + halfPrice Y t := by
  have eq : coverage Y s l =
      ∑ S, ((if s ∈ S.val then Y S / 2 else 0) + (if s ∈ S.val then Y S / 2 else 0) +
        Y S * entries S.val s l) := by
    refine sum_congr rfl fun S _ => ?_
    rcases (hn S).eq_or_lt with hz|hp
    · simp [← hz]
    rw [hit_eq (once S hp)]
    split <;> ring
  simp only [sum_add_distrib] at eq
  rw [← toll_entries Y h] at eq
  unfold halfPrice at *
  linarith

end ATSP.Path
