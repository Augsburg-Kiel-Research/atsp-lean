/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Laminar
public import ATSP.LP.Path
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The two unbounded cut relaxations

A positive artificial cost on the diagonal ensures that an optimizer uses
no loops. This avoids extra equality rows, and neither the support price
equations nor the optimum depend on the diagonal convention. -/

@[expose] public section
namespace ATSP.Prices
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset V}
variable {s t : V} {x : Amount V}

def arcCost (c : DirectedMetric V) : Amount V := fun e => c.cost e.1 e.2
def penalized (c : DirectedMetric V) : Amount V :=
  fun e => if e.1 = e.2 then 1 else c.cost e.1 e.2

omit [DecidableEq V] in
theorem arc_price (c : DirectedMetric V) (x : Amount V) :
    arcCost c ⬝ᵥ x = price c.cost x := by
  rw [dotProduct, Fintype.sum_prod_type]
  rfl

theorem penalized_price (c : DirectedMetric V) (h : ∀ i, x (i,i) = 0) :
    penalized c ⬝ᵥ x = price c.cost x := by
  rw [← arc_price, dotProduct, dotProduct]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  by_cases he : i = j <;> simp [penalized, arcCost, he, h]

theorem priced (c : DirectedMetric V) {b : V → ℚ} (h : ∃ u, Feasible B b u) :
    ∃ x, Feasible B b x ∧ (∀ i, x (i,i) = 0) ∧
      (∀ u, Feasible B b u → (∀ i, u (i,i) = 0) → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore B → ℚ) (π : V → ℚ), System b (arcCost c) x Y π := by
  have hc : 0 ≤ penalized c := by
    intro e
    unfold penalized
    split
    · exact zero_le_one
    · exact c.nonneg _ _
  obtain ⟨x,hx,Y,π,H⟩ := exists_system hc h
  have diag (i) : x (i,i) = 0 := by
    by_contra hn
    have hc' := H.cost (i,i) ((show 0 ≤ x (i,i) from hx.nonneg _).lt_of_ne (Ne.symm hn))
    simp [charge, enters, penalized] at hc'
  refine ⟨x,hx.toFeasible,diag,fun u hu hd => ?_,Y,π,H.nonneg,H.tight,H.laminar,H.strong,
    fun e he => ?_, ?_⟩
  · rw [← penalized_price c diag, ← penalized_price c hd]
    exact hx.minimal u hu
  · obtain ⟨i,j⟩ := e
    have hne : i ≠ j := by rintro rfl; rw [diag] at he; exact lt_irrefl _ he
    simpa [penalized, arcCost, hne] using H.cost (i,j) he
  · rw [H.total, penalized_price c diag, arc_price]

theorem ones_cut (h : B.Nonempty) (S : Shore B) :
    1 ≤ incoming (fun _ => 1) S.val := by
  obtain ⟨u,hu⟩ := S.property.1
  obtain ⟨v,hv⟩ := h
  have hm : v ∈ univ \ S.val := mem_sdiff.mpr
    ⟨mem_univ v,fun h => disjoint_left.mp S.property.2 h hv⟩
  unfold incoming
  refine le_trans ?_ (single_le_sum (f := fun _ => ∑ _ ∈ univ \ S.val, (1:ℚ))
    (fun _ _ => sum_nonneg fun _ _ => zero_le_one) hu)
  exact single_le_sum (f := fun _ => (1:ℚ)) (fun _ _ => zero_le_one) hm

theorem tour_iff (r : V) :
    TourFeasible x ↔ Feasible {r} 0 x ∧ ∀ i, x (i,i) = 0 := by
  constructor
  · intro hx
    refine ⟨⟨hx.nonneg,hx.balance,fun S => hx.cut _ S.property.1 ?_⟩,hx.diag⟩
    exact fun h => (disjoint_singleton_right.mp S.property.2) (h.symm ▸ mem_univ r)
  · rintro ⟨h,hd⟩
    refine ⟨h.nonneg,hd,h.balance,fun S hS hs => ?_⟩
    by_cases hr : r ∈ S
    · rw [← outgoing_compl, cut_balance h.balance]
      exact h.cut ⟨_, sdiff_nonempty.mpr fun t => hs (Subset.antisymm (subset_univ S) t),
        disjoint_singleton_right.mpr fun h => (mem_sdiff.mp h).2 hr⟩
    · exact h.cut ⟨S,hS,disjoint_singleton_right.mpr hr⟩

def terminals (s t : V) (i : V) : ℚ := (if i = s then 1 else 0) - (if i = t then 1 else 0)

theorem path_iff (hst : s ≠ t) :
    PathFeasible s t x ↔ Feasible {s,t} (terminals s t) x ∧ ∀ i, x (i,i) = 0 := by
  constructor
  · intro h
    refine ⟨⟨h.nonneg,h.balance,fun S => h.cut _ S.property.1 ?_ ?_⟩,h.diag⟩
    · exact fun hs => disjoint_left.mp S.property.2 hs (by simp)
    · exact fun ht => disjoint_left.mp S.property.2 ht (by simp)
  · rintro ⟨h,hd⟩
    exact ⟨hst,h.nonneg,hd,h.balance,fun S hS hs ht =>
      h.cut ⟨S,hS,by simp [disjoint_insert_right, hs, ht]⟩⟩

theorem tour (c : DirectedMetric V) (r : V) :
    ∃ x, TourFeasible x ∧ (∀ u, TourFeasible u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {r} → ℚ) (π : V → ℚ), System 0 (arcCost c) x Y π ∧
        ∑ S, Y S = price c.cost x := by
  have h : Feasible {r} 0 (fun _ => 1) :=
    ⟨fun _ => zero_le_one,by simp [div],ones_cut (singleton_nonempty _)⟩
  obtain ⟨x,hx,hd,hm,Y,π,H⟩ := priced c ⟨_,h⟩
  exact ⟨x,(tour_iff r).mpr ⟨hx,hd⟩,fun u hu => hm u ((tour_iff r).mp hu).1 hu.diag,
    Y,π,H,by simpa [value,arc_price] using H.total⟩

theorem path (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ x, PathFeasible s t x ∧ (∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {s,t} → ℚ) (π : V → ℚ), System (terminals s t) (arcCost c) x Y π ∧
        (∑ S, Y S) + (π s - π t) = price c.cost x := by
  have h : Feasible {s,t} (terminals s t) (closePath t s (fun _ => 1)) := by
    refine ⟨fun e => ?_,fun i => ?_,fun S => ?_⟩
    · simp only [closePath, Pi.add_apply, Pi.single_apply, Pi.zero_apply]
      exact add_nonneg zero_le_one (by split <;> simp)
    · rw [div_closePath]; simp [div, terminals]
    · rw [incoming_closePath]
      exact (ones_cut (insert_nonempty _ _) S).trans (le_add_of_nonneg_right (by split <;> simp))
  obtain ⟨x,hx,hd,hm,Y,π,H⟩ := priced c ⟨_,h⟩
  refine ⟨x,(path_iff hst).mpr ⟨hx,hd⟩,fun u hu => hm u ((path_iff hst).mp hu).1 hu.diag,
    Y,π,H,?_⟩
  simpa [value,terminals,sub_mul,sum_sub_distrib,arc_price] using H.total

end ATSP.Prices
