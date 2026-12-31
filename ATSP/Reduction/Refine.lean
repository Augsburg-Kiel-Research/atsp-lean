/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From simultaneous cuts to a binary decomposition -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} [DecidableEq V] {c : DirectedMetric V} {l : List V} {U : Finset V}
    {ps qs : List (Piece V)} {A b B : ℕ} {G : Grid c U} {K : Finset ℕ}

def Funded (c : DirectedMetric V) (l : List V) (A b : ℕ) (U : Finset V)
    (ps qs : List (Piece V)) : Prop :=
  ∃ w, Decomp c (states l (cap A)) U ps w ∧ credit A b*(w:ℝ) ≤ energy c ps qs

def Smaller (c : DirectedMetric V) (l : List V) (A : ℕ) (U : Finset V) : Prop :=
  ∀ {S xs ys B}, S.card < U.card → 2 ≤ B → B ≤ cap A →
    Part l S xs ys B → Funded c l A B S xs ys

def CutFunded (G : Grid c U) (l : List V) (A B : ℕ) (K : Finset ℕ)
    (ps qs : List (Piece V)) (S : Finset V) : Prop :=
  ∃ w, Decomp c (states l (cap A)) S (cut S ps) w ∧
    credit A B*(G.D:ℝ)*w ≤ toll (G.discount K) (edges (cut S ps) (cut S qs))

theorem Plan.slab_funded (P : Plan G ps qs A b B K) (p : Part l U ps qs b)
    (hl : ∀ i, i ∈ l) (ih : Smaller c l A U) {i j n : ℕ}
    (hi : i ∈ K ∨ i = 0) (hj : j ∈ K ∨ j = G.m+1)
    (hne : (slab U G.f i j).Nonempty) (hn : (slab U G.f i j).card ≤ n) :
    CutFunded G l A B K ps qs (slab U G.f i j) := by
  induction n generalizing i j with
  | zero => have := Finset.card_pos.mpr hne; omega
  | succ n rec =>
    have w := P.window p hi hj hne
    by_cases h : ∃ k ∈ K, Divides G.f k (slab U G.f i j)
    · obtain ⟨k,hk,hdiv⟩ := h
      have cp := bisect_slab hdiv
      obtain ⟨u,tu,hu⟩ := rec hi (Or.inl hk) cp.left
        (Nat.le_of_lt_succ (cp.smaller_left.trans_le hn))
      obtain ⟨v,tv,hv⟩ := rec (Or.inl hk) hj cp.right
        (Nat.le_of_lt_succ (cp.smaller_right.trans_le hn))
      refine ⟨u+v,.fork (w.allowed hl P.upper) cp.union_eq cp.smaller_left cp.smaller_right
        (cp.split ps) tu tv,?_⟩
      rw [Rat.cast_add,mul_add]
      exact (add_le_add hu hv).trans (by
        exact_mod_cast cp.edges_le ps qs (G.discount_nonneg K))
    · have hlt := P.smaller (Finset.filter_subset _ _) h
      obtain ⟨u,tu,hu⟩ := ih hlt P.lower P.upper w
      refine ⟨u,tu,?_⟩
      rw [clear_toll (show Inactive G.f K _ from h) w.p_in w.q_in,Rat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left hu (by exact_mod_cast G.pos.le : (0:ℝ) ≤ G.D)]

theorem Plan.funded (P : Plan G ps qs A b B K) (p : Part l U ps qs b)
    (hl : ∀ i, i ∈ l) (ih : Smaller c l A U) : Funded c l A b U ps qs := by
  have hh := P.slab_funded p hl ih (Or.inr rfl) (Or.inr rfl) (G.all.symm ▸ p.inhabited)
    (le_refl _)
  rw [G.all] at hh
  unfold CutFunded at hh
  rw [cut_all p.p_in,cut_all p.q_in] at hh
  obtain ⟨u,tu,hu⟩ := hh
  refine ⟨u,tu,?_⟩
  have hp : (0:ℝ) < G.D := by exact_mod_cast G.pos
  apply le_of_mul_le_mul_left _ (mul_pos (credit_pos A B) hp)
  linarith only [mul_le_mul_of_nonneg_left hu (credit_pos A b).le,P.payment]

end ATSP.Reduction
