/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Locations
public import ATSP.Network.Tolls
public import ATSP.Cover.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Geometry of the ordinary gates

Each gate carries a set of mandatory visits and a cost cap valid for all
pairs of its permitted locations. An optional gate can have an empty set
of mandatory visits. Its two positions are still joined whenever used.
-/

@[expose] public section
namespace ATSP.Network.Gates
open Finset ATSP.Path Attachment

variable {U E G V : Type*} [Fintype E] [Fintype G] [DecidableEq G]
    [DecidableEq V] [Fintype V] {B : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π b : V → ℚ} {c : DirectedMetric V}
    {A : Gates U E G} {u : E → ℚ} {v : G → ℚ}

structure Geometry (A : Gates U E G) (x : Amount V) (Y : Prices.Shore B → ℚ)
    (u : E → ℚ) (v : G → ℚ) where
  base : U → V
  left : E → V
  right : E → V
  leg : E → List V
  demand : G → Finset V
  area : G → Finset V
  start : ∀ i j, (A.wire i).1 = .inl j → 0 < A.amount i → left i = base j
  stop : ∀ i j, (A.wire i).2 = .inl j → 0 < A.amount i → right i = base j
  path : ∀ i, 0 < A.amount i → SupportWalk x (left i) (right i) (leg i)
  price : ∀ i, 0 < A.amount i → charge (Path.toll Y) (left i) (leg i) ≤ u i
  between : ∀ g i j, (A.wire i).2 = .inr g → (A.wire j).1 = .inr g →
    0 < A.amount i → 0 < A.amount j →
    ∃ l, Route x (area g) (right i) (left j) l ∧
      charge (Path.toll Y) (right i) l ≤ v g ∧ demand g ⊆ (right i :: l).toFinset

variable {D : Geometry A x Y u v} {z : E ⊕ G → ℚ}

def Joined (D : Geometry A x Y u v) (z : E ⊕ G → ℚ) (S : Finset V) : Prop :=
  (∀ i, z (.inl i) ≠ 0 → ∀ k ∈ D.left i :: D.leg i, D.left i ∈ S ↔ k ∈ S) ∧
  (∀ g, z (.inr g) ≠ 0 → ∀ i j, (A.wire i).2 = .inr g → (A.wire j).1 = .inr g →
    z (.inl i) ≠ 0 → z (.inl j) ≠ 0 →
    (D.right i ∈ S ↔ D.left j ∈ S) ∧
    (∀ k ∈ D.demand g, D.right i ∈ S ↔ k ∈ S) ∧
    ∃ l, Route x (D.area g) (D.right i) (D.left j) l ∧
      D.demand g ⊆ (D.right i :: l).toFinset ∧
      ∀ k ∈ D.right i :: l, D.right i ∈ S ↔ k ∈ S)

def Links (D : Geometry A x Y u v) (Z : Finset V) : Prop :=
  ∀ z, (A.circuit u v).Rounding z → ∀ S, Joined D z S → Uniform S Z ∧ Attachment.Expansion S univ Z

/-- Choose the position and support realization after seeing the integral flow. -/
theorem Geometry.draw (D : Geometry A x Y u v) (r : V) (h : (A.circuit u v).Rounding z) :
    ∃ (s : U ⊕ G × Bool → V) (w : E ⊕ G → List V),
      (∀ e, z e ≠ 0 → SupportWalk x (s ((A.circuit u v).edge e).1)
        (s ((A.circuit u v).edge e).2) (w e)) ∧
      (∀ e, z e ≠ 0 → charge (Path.toll Y) (s ((A.circuit u v).edge e).1) (w e)
        ≤ (A.circuit u v).toll e) ∧
      ∀ S : Finset V, (∀ e, z e ≠ 0 → ∀ i ∈ s ((A.circuit u v).edge e).1 :: w e,
        s ((A.circuit u v).edge e).1 ∈ S ↔ i ∈ S) → Joined D z S := by
  classical
  obtain ⟨a,d,ha,hd,contact⟩ := positions h r D.left D.right
  let s : U ⊕ G × Bool → V := Sum.elim D.base fun p => if p.2 then d p.1 else a p.1
  have left (i) (hi : z (.inl i) ≠ 0) : s (port true (A.wire i).1) = D.left i := by
    cases he : (A.wire i).1 with
    | inl j => exact (D.start i j he (positive h hi)).symm
    | inr g => exact hd i g he hi
  have right (i) (hi : z (.inl i) ≠ 0) : s (port false (A.wire i).2) = D.right i := by
    cases he : (A.wire i).2 with
    | inl j => exact (D.stop i j he (positive h hi)).symm
    | inr g => exact ha i g he hi
  have step (g) : ∃ l, z (.inr g) ≠ 0 → Route x (D.area g) (a g) (d g) l ∧
      charge (Path.toll Y) (a g) l ≤ v g ∧ D.demand g ⊆ (a g :: l).toFinset := by
    by_cases hg : z (.inr g) = 0
    · exact ⟨[],fun hn => (hn hg).elim⟩
    obtain ⟨⟨i,hi,hi',he⟩,⟨j,hj,hj',he'⟩⟩ := contact g hg
    rw [he,he']
    obtain ⟨l,hl⟩ := D.between g i j hi hj hi' hj'
    exact ⟨l,fun _ => hl⟩
  choose middle hm using step
  refine ⟨s,Sum.elim D.leg middle,?_,?_,?_⟩
  · rintro (i|g) hi
    · change SupportWalk x (s (port true (A.wire i).1)) (s (port false (A.wire i).2)) (D.leg i)
      rw [left i hi,right i hi]
      exact D.path i (positive h hi)
    · exact (hm g hi).1.walk
  · rintro (i|g) hi
    · change charge _ (s (port true (A.wire i).1)) (D.leg i) ≤ u i
      rw [left i hi]
      exact D.price i (positive h hi)
    · exact (hm g hi).2.1
  · intro S closed
    constructor
    · intro i hi
      have hh := closed (.inl i) hi
      change ∀ k ∈ s (port true (A.wire i).1) :: D.leg i,
        s (port true (A.wire i).1) ∈ S ↔ k ∈ S at hh
      rw [left i hi] at hh
      exact hh
    · intro g hg i j hi hj hi' hj'
      rw [← ha i g hi hi',← hd j g hj hj']
      have hh : ∀ k ∈ a g :: middle g, a g ∈ S ↔ k ∈ S := closed (.inr g) hg
      exact ⟨hh _ (Cover.Interval.last_mem (hm g hg).1.walk),
        (fun k hk => hh _ (List.mem_toFinset.mp ((hm g hg).2.2 hk))),
        middle g,(hm g hg).1,(hm g hg).2.2,hh⟩

theorem Geometry.plan [Fintype U] (D : Geometry A x Y u v) (r : V)
    (sys : Prices.System b (Prices.arcCost c) x Y π) {Z : Finset V} (links : Links D Z) :
    ∃ p : Plan V c, p.price = (∑ e, u e * A.amount e) + ∑ g, v g * A.load g := by
  have spec : (A.circuit u v).Decodes c 0 := by
    apply Circuit.of_routes sys
    intro z h
    obtain ⟨s,w,hw,hb,hc⟩ := D.draw r h
    refine ⟨s,w,Z,hw,?_,fun S hs => links z h S (hc S hs)⟩
    rw [zero_add]
    refine sum_le_sum fun e _ => ?_
    by_cases he : z e = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_right (hb e he) (h.nn e)
  obtain ⟨p,hp⟩ := Circuit.plan spec
  exact ⟨p,by rw [hp,zero_add,bill]⟩

end ATSP.Network.Gates
