/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactProjection
public import ATSP.Network.Excursion

/-! # The initial LPs and the subtree adjustment

All three use the same polynomial row and column types. The first
two minimize the original objective. Lemma 3 needs only feasibility at
the specified demand, with no search over candidate lower bounds.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Matrix

variable {V : Type*} [DecidableEq V] [Fintype V] {T B : Finset V} {s t : V}
    {x φ y : Amount V} {b : ℚ}

def initial (B : Finset V) (d : V → ℚ) : Input V where
  block := univ \ B
  demand := 1
  balance := d
  lock e := decide (e.1 = e.2)
  fixed := 0
  complement := false
  offset := 0

def tour (r : V) : Input V := initial {r} 0
def path (s t : V) : Input V := initial {s,t} (Prices.terminals s t)

theorem initial_capacity (B : Finset V) (d : V → ℚ) (x : Amount V) :
    (initial B d).capacity x = x := by
  ext e
  simp [Input.capacity,Input.sign,initial]

theorem initial_valid (B : Finset V) (d : V → ℚ) (x : Amount V) :
    (initial B d).Valid x ↔ Prices.Feasible B d x ∧ ∀ i, x (i,i) = 0 := by
  constructor
  · intro hx
    refine ⟨⟨hx.nonneg,hx.balance,fun D => ?_⟩,fun i => hx.lock _ (by simp [initial])⟩
    have H := hx.cut ⟨D.val,D.property.1,subset_sdiff.mpr ⟨subset_univ _,D.property.2⟩⟩
    rw [initial_capacity] at H
    exact H
  · rintro ⟨h,hd⟩
    refine ⟨h.nonneg,h.balance,?_,by rw [initial_capacity]; exact h.nonneg,fun D => ?_⟩
    · rintro ⟨i,j⟩ he
      have eq : i = j := of_decide_eq_true he
      subst j
      exact hd i
    · rw [initial_capacity]
      exact h.cut ⟨D.val,D.property.1,(subset_sdiff.mp D.property.2).2⟩

theorem tour_valid (r : V) (x : Amount V) :
    (tour r).Valid x ↔ TourFeasible x :=
  (initial_valid _ _ x).trans (Prices.tour_iff r).symm

theorem path_valid (hst : s ≠ t) (x : Amount V) :
    (path s t).Valid x ↔ PathFeasible s t x :=
  (initial_valid _ _ x).trans (Prices.path_iff hst).symm

theorem tour_projection (r : V) (x : Amount V) :
    (∃ z, 0 ≤ z ∧ (tour r).matrix *ᵥ z = (tour r).rhs ∧ project z = x) ↔
      TourFeasible x := by
  rw [← tour_valid r, ← Input.projection]
  simp only [Input.Feasible,and_assoc]

theorem path_projection (hst : s ≠ t) (x : Amount V) :
    (∃ z, 0 ≤ z ∧ (path s t).matrix *ᵥ z = (path s t).rhs ∧ project z = x) ↔
      PathFeasible s t x := by
  rw [← path_valid hst, ← Input.projection]
  simp only [Input.Feasible,and_assoc]

theorem root_flows (r : V) (x : Amount V) :
    (∃ z, (tour r).Feasible z ∧ project z = x) ↔
      (∀ e, 0 ≤ x e) ∧ (∀ i, x (i,i) = 0) ∧ (∀ i, div x i = 0) ∧ RootFlows r x :=
  ((Input.projection _ _).trans (tour_valid r x)).trans (tourFeasible_iff_rootFlows r x)

theorem tour_optimum (r : V) (c : DirectedMetric V) (x : Amount V) :
    (∃ z, Optimal (tour r) c z ∧ project z = x) ↔
      TourFeasible x ∧ ∀ u, TourFeasible u → price c.cost x ≤ price c.cost u :=
  optimum (tour_valid r) c x

theorem path_optimum (hst : s ≠ t) (c : DirectedMetric V) (x : Amount V) :
    (∃ z, Optimal (path s t) c z ∧ project z = x) ↔
      PathFeasible s t x ∧ ∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u :=
  optimum (path_valid hst) c x

def subtree (T : Finset V) (x φ : Amount V) (b : ℚ) : Input V where
  block := T
  demand := b
  balance := div φ
  lock e := decide (¬ Subtree.inside T e)
  fixed := φ
  complement := true
  offset := x

theorem subtree_capacity (T : Finset V) (x φ y : Amount V) (b : ℚ) :
    (subtree T x φ b).capacity y = x - y := by
  ext e
  simp [Input.capacity,Input.sign,subtree]

theorem subtree_valid (T : Finset V) (x φ y : Amount V) (b : ℚ) :
    (subtree T x φ b).Valid y ↔ Subtree.Good T x φ y b := by
  constructor
  · intro h
    have hu := h.cap
    rw [subtree_capacity] at hu
    refine ⟨⟨h.nonneg,fun e => sub_nonneg.mp (hu e),fun e he =>
      h.lock e (decide_eq_true he), h.balance⟩, fun D => ?_⟩
    rw [← subtree_capacity T x φ y b]
    exact h.cut D
  · rintro ⟨h,hc⟩
    refine ⟨h.lower,h.balance,fun e hl => h.same e (of_decide_eq_true hl),?_,fun D => ?_⟩
    · rw [subtree_capacity]
      exact fun e => sub_nonneg.mpr (h.upper e)
    · rw [subtree_capacity]
      exact hc D

theorem subtree_projection (T : Finset V) (x φ y : Amount V) (b : ℚ) :
    (∃ z, 0 ≤ z ∧ (subtree T x φ b).matrix *ᵥ z = (subtree T x φ b).rhs ∧ project z = y) ↔
      Subtree.Good T x φ y b := by
  rw [← subtree_valid, ← Input.projection]
  simp only [Input.Feasible,and_assoc]

/-- The adjustment LP is feasible at the requested bound, and any
feasible answer suffices for the downstream construction. -/
theorem lemma_three (hx : TourFeasible x) (hφ : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (ht : T.Nonempty) (hp : T ≠ univ) (hb : ∀ i ∈ T, 0 ≤ div φ i) :
    let b := 1 - outgoing φ T
    let p := subtree T x φ b
    (∃ z, p.Feasible z) ∧ ∀ z, p.Feasible z → Subtree.Good T x φ (project z) b := by
  obtain ⟨y,h⟩ := Subtree.adjust hx hφ hu ht hp hb
  obtain ⟨z,hz,_⟩ := ((subtree_valid T x φ y _).mpr h).extend
  exact ⟨⟨z,hz⟩,fun _ hu => (subtree_valid _ _ _ _ _).mp hu.valid⟩

end ATSP.Runtime.Compact
