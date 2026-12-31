/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Refine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded-width geometry for prescribed paths

This proves the existence assertion of Lemma 12. The local form inducts on
the part cardinality, with a credit depending only on the current width.
-/

@[expose] public section
namespace ATSP.Reduction

open Cslib.Algorithms.Lean.TSP

variable {V : Type*} [DecidableEq V] [Fintype V] {c : DirectedMetric V}
    {l : List V} {U : Finset V} {ps qs : List (Piece V)} {A b : ℕ}

theorem Part.funded (p : Part l U ps qs b) (ha : 4 ≤ A) (hl : ∀ i, i ∈ l)
    (hb : 2 ≤ b) (hc : b ≤ cap A) {n : ℕ} (hn : U.card ≤ n) :
    Funded c l A b U ps qs := by
  induction n generalizing U ps qs b with
  | zero => have := Finset.card_pos.mpr p.inhabited; omega
  | succ n ih =>
    obtain ⟨G⟩ := grid_exists c p.inhabited
    by_cases h : credit A b*b*G.d ≤ (energy c ps qs:ℝ)
    · refine ⟨_,.leaf (p.allowed hl hc) p.p_in p.p_cover G.diam,?_⟩
      obtain ⟨i,hi⟩ := p.inhabited
      have hd : (0:ℝ) ≤ G.d := by exact_mod_cast (c.nonneg i i).trans (G.diam _ hi _ hi)
      have hw : (ps.length:ℝ) ≤ b := Nat.cast_le.mpr ((Nat.le_add_right _ _).trans p.width)
      rw [Rat.cast_mul,Rat.cast_natCast,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (credit_pos A b).le) hd).trans h
    · obtain ⟨B,K,P⟩ := plan_exists (ps := ps) (qs := qs) G ha hb hc (lt_of_not_ge h)
      apply P.funded p hl
      intro S xs ys B hlt hB hcap hw
      exact ih hw hB hcap (Nat.le_of_lt_succ (hlt.trans_le hn))

omit [DecidableEq V] in
theorem root_part {s t : V} {xs ys : List V} (hx : Spans s t xs) (hy : Spans s t ys) :
    Part (full s t xs).visits Finset.univ [full s t ys] [full s t xs] 2 := by
  refine ⟨⟨s,Finset.mem_univ _⟩,fun _ _ => Finset.mem_univ _,fun _ _ => Finset.mem_univ _,
    fun i _ => List.mem_append_left _ (mem_full hy i),
    fun i _ => List.mem_append_left _ (mem_full hx i),?_,le_rfl⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨[],[],by simp⟩

theorem lemma_twelve (c : DirectedMetric V) (s t : V) {α δ : ℚ}
    (ha : 4 ≤ A) (hd : 0 < δ) (hA : 4*(α+1) ≤ δ*A) :
    Decomposes c (cap A) s t α δ := by
  intro xs hx ys hy
  obtain ⟨w,tree,hw⟩ := (root_part hx.1 hy.1).funded (c := c) ha (mem_full hx.1) le_rfl
    ((two_threshold A).trans (threshold_le A)) (le_refl _)
  refine ⟨w,tree,?_⟩
  rw [initial_credit ha,energy,full_bill,full_bill] at hw
  have hh : (A:ℚ)*w ≤ 4*(walkCost c.cost s ys t + walkCost c.cost s xs t) := by
    have hu : (A:ℝ)*w ≤ 4*↑(walkCost c.cost s ys t + walkCost c.cost s xs t) := by
      linarith only [hw]
    exact_mod_cast hu
  have hw' : 0 ≤ w := by
    -- Every leaf has nonnegative weight, as its fragments stay in a set
    -- of nonnegative diameter.
    clear hh hw
    generalize (Finset.univ : Finset V) = U at tree
    generalize [full s t ys] = ps at tree
    induction tree with
    | @leaf U ps d allowed within _ hdiam =>
      cases ps with
      | nil => simp
      | cons p ps =>
        exact mul_nonneg (Nat.cast_nonneg _)
          ((c.nonneg _ _).trans (hdiam _ within.start _ within.start))
    | fork _ _ _ _ _ _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  linarith only [mul_le_mul_of_nonneg_right hA hw',mul_le_mul_of_nonneg_left hh hd.le]

end ATSP.Reduction
