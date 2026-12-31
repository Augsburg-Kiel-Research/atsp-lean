/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Budget
import Mathlib.Tactic.Linarith

/-! # Simultaneous cuts of a part and all intermediate slabs -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

structure Part (l : List V) (U : Finset V) (ps qs : List (Piece V)) (b : ℕ) : Prop where
  inhabited : U.Nonempty
  p_in : Within U ps
  q_in : Within U qs
  p_cover : Covers U ps
  q_cover : Covers U qs
  intervals : Intervals l qs
  width : ps.length + qs.length ≤ b

structure Plan {c : DirectedMetric V} {U : Finset V} (G : Grid c U)
    (ps qs : List (Piece V)) (A b B : ℕ) (K : Finset ℕ) : Prop where
  lower : 2 ≤ B
  upper : B ≤ cap A
  selected : K ⊆ G.levels
  nonempty : K.Nonempty
  narrow : ∀ i ∈ K, b + 2*hits G.f i (edges ps qs) ≤ B
  payment : credit A b*(toll (G.discount K) (edges ps qs):ℝ) ≤
    credit A B*(G.D:ℝ)*(energy c ps qs:ℝ)

variable {c : DirectedMetric V} {l : List V} {U : Finset V} {ps qs : List (Piece V)}
    {A b B : ℕ} {G : Grid c U} {K : Finset ℕ}

theorem plan_exists (G : Grid c U) (ha : 4 ≤ A) (hb : 2 ≤ b) (hu : b ≤ cap A)
    (hfail : (energy c ps qs:ℝ) < credit A b*b*G.d) :
    ∃ B K, Plan G ps qs A b B K := by
  let H := (G.D:ℝ)*(energy c ps qs:ℝ)
  let u := fun i => hits G.f i (edges ps qs)
  have hc : (↑(G.levels.sum u):ℝ) ≤ H := by
    unfold u H
    exact_mod_cast G.capacity ps qs
  have hh : H < credit A b*b*G.levels.card := by
    have hm : G.levels.card = G.m := by simp [Grid.levels,Nat.card_Ioc]
    have hs : (G.m:ℝ) = G.D*(G.d:ℝ) := by exact_mod_cast G.size
    rw [hm,hs]
    unfold H
    linarith only [mul_lt_mul_of_pos_left hfail (by exact_mod_cast G.pos : (0:ℝ) < G.D)]
  obtain ⟨B,K,h₁,h₂,h₃,h₄,h₅,h₆⟩ := choose_levels ha hb hu hc hh
  refine ⟨B,K,h₁,h₂,h₃,h₄,h₅,?_⟩
  rw [G.room,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,mul_assoc (credit A B)]
  exact h₆

variable [DecidableEq V]

theorem Part.allowed (h : Part l U ps qs b) (hl : ∀ i, i ∈ l) (hu : b ≤ cap A) :
    (U,ports ps) ∈ states l (cap A) :=
  mem_states hl ((Nat.le_add_right _ _).trans (h.width.trans hu))
    ((Nat.le_add_left _ _).trans (h.width.trans hu)) h.intervals h.q_in h.q_cover

theorem Part.restrict (h : Part l U ps qs b) {S : Finset V} (hs : S ⊆ U)
    (hne : S.Nonempty) (hw : (cut S ps).length + (cut S qs).length ≤ B) :
    Part l S (cut S ps) (cut S qs) B := by
  have hd : Disjoint S (U \ S) := Finset.disjoint_sdiff
  have hu : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset hs
  have hi := ((split_cut hd hu h.q_in).intervals h.intervals).1
  exact ⟨hne,cut_within _ _,cut_within _ _,cut_covers h.p_cover hs,
    cut_covers h.q_cover hs,hi,hw⟩

omit [DecidableEq V] in
theorem Plan.boundary (P : Plan G ps qs A b B K) (p : Part l U ps qs b) {k : ℕ}
    (hk : k ∈ K ∨ k = 0 ∨ k = G.m+1) : b + 2*hits G.f k (edges ps qs) ≤ B := by
  rcases hk with h|h
  · exact P.narrow _ h
  obtain ⟨i,hi⟩ := P.nonempty
  have hz : hits G.f k (edges ps qs) = 0 := by
    apply hits_zero
    intro e he hj
    have hm := G.le _ (edge_mem p.p_in p.q_in he).2
    unfold jumps at hj
    omega
  have := P.narrow _ hi
  omega

theorem Plan.window (P : Plan G ps qs A b B K) (p : Part l U ps qs b) {i j : ℕ}
    (hi : i ∈ K ∨ i = 0) (hj : j ∈ K ∨ j = G.m+1)
    (hne : (slab U G.f i j).Nonempty) :
    Part l (slab U G.f i j) (cut (slab U G.f i j) ps) (cut (slab U G.f i j) qs) B := by
  apply p.restrict (S := slab U G.f i j) (Finset.filter_subset _ _) hne
  have hl := P.boundary p (hi.imp_right Or.inl)
  have hh := P.boundary p (hj.imp_right Or.inr)
  rw [edges,hits_append] at hl hh
  have hw := p.width
  have hp := slab_bound (f := G.f) (l := i) (h := j) p.p_in
  have hq := slab_bound (f := G.f) (l := i) (h := j) p.q_in
  omega

end ATSP.Reduction
