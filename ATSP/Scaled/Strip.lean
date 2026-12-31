/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Bands
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Splitting one interval among several gates -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

variable {G V : Type*} {x : Amount V} {e : V × V} {C : Finset ℚ} {u v : ℚ}

theorem segment (hc : 0 ∈ C) (hu : u ∈ C) (hv : v ∈ C)
    (hn : 0 ≤ u) (hle : u ≤ v) (hx : v ≤ x e) (b : ℚ) :
    (∑ i : C, portion C x (e,i) * (if u < i.val ∧ i.val ≤ v then b else 0)) = (v-u)*b := by
  have ht := packet_prefix hc hu hn (hle.trans hx)
  have ht' := packet_prefix hc hv (hn.trans hle) hx
  conv => rhs; rw [← ht',← ht,← sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt i.val u with h|h
  · simp [h,h.trans hle,h.not_gt]
  · simp [h,h.not_ge,mul_ite]

def atGate (f : G → ℚ) (a : Option G) : ℚ := a.elim 0 f

/-- Only upper endpoints are recorded. Extra cuts forced by another
gate or another stage do not change the recovered amount. -/
structure Strip (A : Finset G) (w : G → ℚ) (u : ℚ) where
  cuts : Finset ℚ
  size : cuts.card ≤ A.card
  stop : u + ∑ g ∈ A, w g ∈ insert u cuts
  select : ℚ → Option G
  range : ∀ t, select t ≠ none ↔ u < t ∧ t ≤ u + ∑ g ∈ A, w g
  used : ∀ t g, select t = some g → 0 < w g
  recover : ∀ {V : Type*} {x : Amount V} {e : V × V} {C : Finset ℚ},
    0 ∈ C → u ∈ C → cuts ⊆ C → 0 ≤ u → u + ∑ g ∈ A, w g ≤ x e →
    ∀ f : G → ℚ, (∑ i : C, portion C x (e,i) * atGate f (select i)) =
      ∑ g ∈ A, w g * f g

theorem strip_exists (A : Finset G) (w : G → ℚ) (hw : ∀ g, 0 ≤ w g)
    (u : ℚ) : Nonempty (Strip A w u) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨⟨∅,by simp,by simp,fun _ => none,
      fun t => by simp,fun t g h => by contradiction,
      fun _ _ _ _ _ _ => by simp [atGate]⟩⟩
  | @insert g A hn ih =>
    obtain ⟨s⟩ := ih
    let a := u + ∑ j ∈ A, w j
    let b := a + w g
    have le : a ≤ b := le_add_of_nonneg_right (hw g)
    have eq : u + ∑ j ∈ insert g A, w j = b := by
      rw [sum_insert hn,add_comm (w g),← add_assoc]
    let sel := fun t => if a < t ∧ t ≤ b then some g else s.select t
    refine ⟨⟨insert b s.cuts,?_,?_,sel,?_,?_,?_⟩⟩
    · rw [card_insert_of_notMem hn]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right s.size _)
    · rw [eq]
      exact mem_insert_of_mem (mem_insert_self _ _)
    · intro t
      rw [eq]
      have h : u ≤ a := le_add_of_nonneg_right (sum_nonneg fun _ _ => hw _)
      unfold sel
      split
      · next ht => exact iff_of_true (by simp) ⟨h.trans_lt ht.1,ht.2⟩
      · next ht =>
        rw [s.range]
        exact ⟨fun z => ⟨z.1,z.2.trans le⟩,fun z =>
          ⟨z.1,le_of_not_gt fun h => ht ⟨h,z.2⟩⟩⟩
    · intro t k h
      unfold sel at h
      split at h
      · next ht =>
        cases h
        exact (lt_add_iff_pos_right _).mp (ht.1.trans_le ht.2)
      · exact s.used _ _ h
    · intro V x e C hc hu sub hpos hx f
      rw [eq] at hx
      have hb := sub (mem_insert_self _ _)
      have hs := (insert_subset_iff.mp sub).2
      have ha : a ∈ C := (insert_subset hu hs) s.stop
      have h : u ≤ a := le_add_of_nonneg_right (sum_nonneg fun _ _ => hw _)
      have part (i : C) : atGate f (sel i) =
          (if a < i.val ∧ i.val ≤ b then f g else 0) + atGate f (s.select i) := by
        unfold sel
        split
        · next ht =>
          have he : s.select i = none :=
            Classical.byContradiction fun he => ht.1.not_ge ((s.range _).mp he).2
          simp [he,atGate]
        · simp
      simp only [part,mul_add,sum_add_distrib,segment hc ha hb (hpos.trans h) le hx,
        s.recover hc hu hs hpos (le.trans hx),sum_insert hn]
      simp [b]

end ATSP.Scaled
