/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Arms
public import ATSP.Path.SupportWalk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Same-side distances in tolls and original costs

A potential shift leaves the expectation between identically distributed
endpoints unchanged. Thus the original cost of the internal arcs is already
a bound on each same-side toll expectation. Summing needs no coupling of
random choices in different components.
-/

@[expose] public section
namespace ATSP.Path
open Finset Network

variable {V E F : Type*} {x : Amount V} {s t : V} {l : List V}

theorem shift_walk (c w : V → V → ℚ) (ψ : V → ℚ)
    (hc : ∀ i j, 0 < x (i,j) → c i j = w i j + ψ j - ψ i)
    (h : SupportWalk x s t l) : charge c s l = charge w s l + ψ t - ψ s := by
  induction l generalizing s with
  | nil =>
    have e : s = t := h.2
    simp [e,charge]
  | cons i l ih =>
    have h' : SupportWalk x i t l := ⟨h.1.tail,h.2⟩
    rw [charge,charge,hc s i h.1.rel,ih h']
    linarith

/-- Distances with attaining internal walks and an arc upper bound. -/
structure Distances (x : Amount V) (w : V → V → ℚ) (d : DirectedMetric V) : Prop where
  arc : ∀ i j, 0 < x (i,j) → d.cost i j ≤ w i j
  attain : ∀ i j, ∃ l, SupportWalk x i j l ∧ charge w i l = d.cost i j
  least : ∀ i j l, SupportWalk x i j l → d.cost i j ≤ charge w i l

variable {c w : V → V → ℚ} {ψ : V → ℚ} {d : DirectedMetric V}

theorem Distances.shift (h : Distances x w d) (hn : ∀ i j, 0 ≤ c i j)
    (hc : ∀ i j, 0 < x (i,j) → c i j = w i j + ψ j - ψ i) :
    ∃ d' : DirectedMetric V, Distances x c d' ∧
      ∀ i j, d'.cost i j = d.cost i j + ψ j - ψ i := by
  let d' : DirectedMetric V :=
    { cost := fun i j => d.cost i j + ψ j - ψ i
      nonneg := by
        intro i j
        obtain ⟨l,hl,hcost⟩ := h.attain i j
        rw [← hcost,← shift_walk _ _ _ hc hl]
        exact charge_nonneg hn _ _
      diag := by intro i; simp [d.diag]
      triangle := by
        intro i j k
        linarith [d.triangle i j k] }
  refine ⟨d',⟨?_,?_,?_⟩,fun i j => rfl⟩
  · intro i j he
    rw [hc _ _ he]
    change d.cost i j + ψ j - ψ i ≤ _
    linarith [h.arc i j he]
  · intro i j
    obtain ⟨l,hl,hcost⟩ := h.attain i j
    exact ⟨l,hl,by rw [shift_walk _ _ _ hc hl,hcost]⟩
  · intro i j l hl
    rw [shift_walk _ _ _ hc hl]
    change d.cost i j + ψ j - ψ i ≤ _
    linarith [h.least i j l hl]

variable [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]

omit [DecidableEq V] in
theorem exists_distances (x : Amount V) (w : V → V → ℚ) (hn : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, Relation.ReflTransGen (fun u v => 0 < x (u,v)) i j) :
    ∃ d : DirectedMetric V, Distances x w d := by
  obtain ⟨d,route,hroute,cost,least,arc⟩ := support_distances x w hn hs
  exact ⟨d,arc,fun i j => ⟨route i j,hroute i j,cost i j⟩,least⟩

/-- The local inequalities in (30) and Lemma 16, plus the direct
comparison against original cost. -/
theorem same_side_cost (P : Ports V E) (Q : Ports V F)
    (hx : TourFeasible (closed P Q x)) (h : Distances x w d)
    (hn : ∀ i j, 0 ≤ c i j)
    (hc : ∀ i j, 0 < x (i,j) → c i j = w i j + ψ j - ψ i) :
    (∀ v, P.mean (fun u => d.cost u v) + Q.mean (d.cost v) ≤ price w x) ∧
    between Q Q d.cost + between P Q d.cost ≤ price w x ∧
    between P P d.cost + between P Q d.cost ≤ price w x ∧
    P.mean ψ - Q.mean ψ ≤ between P Q d.cost ∧
    between Q Q d.cost + between P P d.cost ≤ 2 * price c x := by
  obtain ⟨d',h',he⟩ := h.shift hn hc
  obtain ⟨lo,hi⟩ := same_side P Q hx w d h.arc
  obtain ⟨lo',hi'⟩ := same_side P Q hx c d' h'.arc
  have eq : d'.cost = fun u v => d.cost u v + ψ v - ψ u := funext fun i => funext (he i)
  have nonneg := between_nonneg P Q d'
  rw [eq,between_potential] at nonneg
  rw [eq,between_potential,between_potential] at lo' hi'
  refine ⟨through_vertex P Q hx w d h.arc,lo,hi,by linarith,?_⟩
  linarith

end ATSP.Path
