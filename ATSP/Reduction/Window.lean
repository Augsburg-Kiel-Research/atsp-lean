/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Part

/-! # Binary splitting and unsplit slabs -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} {c : DirectedMetric V} {U S T : Finset V} {G : Grid c U}
    {K : Finset ℕ} {ps qs : List (Piece V)} {A b B : ℕ}

def Divides (f : V → ℕ) (k : ℕ) (S : Finset V) :=
  (∃ i ∈ S, f i < k) ∧ (∃ j ∈ S, k ≤ f j)

def Inactive (f : V → ℕ) (K : Finset ℕ) (S : Finset V) :=
  ¬∃ k ∈ K, Divides f k S

theorem Plan.smaller (P : Plan G ps qs A b B K) (hs : S ⊆ U) (hn : Inactive G.f K S) :
    S.card < U.card := by
  apply Finset.card_lt_card
  refine ⟨hs,fun hu => ?_⟩
  have he := Finset.Subset.antisymm hs hu
  obtain ⟨k,hk⟩ := P.nonempty
  exact hn ⟨k,hk,he.symm ▸ G.splits (P.selected hk)⟩

theorem clear_toll (hn : Inactive G.f K S) (hp : Within S ps) (hq : Within S qs) :
    toll (G.discount K) (edges ps qs) = G.D*energy c ps qs := by
  have hh (k : ℕ) (hk : k ∈ K) : hits G.f k (edges ps qs) = 0 := by
    apply hits_zero
    intro e he hj
    obtain ⟨hx,hy⟩ := edge_mem hp hq he
    exact hn ⟨k,hk,⟨_,hx,hj.1⟩,⟨_,hy,hj.2⟩⟩
  rw [G.room,Finset.sum_eq_zero hh,Nat.cast_zero,sub_zero]

variable [DecidableEq V]

structure CutPair (S T U : Finset V) : Prop where
  left : S.Nonempty
  right : T.Nonempty
  disjoint : Disjoint S T
  union_eq : S ∪ T = U

theorem bisect_slab {f : V → ℕ} {i j k : ℕ} (h : Divides f k (slab U f i j)) :
    CutPair (slab U f i k) (slab U f k j) (slab U f i j) := by
  obtain ⟨⟨x,hx,hxk⟩,⟨y,hy,hyk⟩⟩ := h
  rw [mem_slab] at hx hy
  refine ⟨⟨x,mem_slab.mpr ⟨hx.1,hx.2.1,hxk⟩⟩,
    ⟨y,mem_slab.mpr ⟨hy.1,hyk,hy.2.2⟩⟩,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hl hr =>
      (mem_slab.mp hl).2.2.not_ge (mem_slab.mp hr).2.1
  · ext v
    rw [Finset.mem_union,mem_slab,mem_slab,mem_slab]
    have h₁ := hx.2.1
    have h₂ := hy.2.2
    by_cases hv : v ∈ U <;> simp [hv]
    omega

namespace CutPair

theorem subset_left (h : CutPair S T U) : S ⊆ U := h.union_eq ▸ Finset.subset_union_left

theorem subset_right (h : CutPair S T U) : T ⊆ U := h.union_eq ▸ Finset.subset_union_right

theorem smaller_left (h : CutPair S T U) : S.card < U.card := by
  obtain ⟨x,hx⟩ := h.right
  exact Finset.card_lt_card ⟨h.subset_left,fun hs =>
    Finset.disjoint_left.mp h.disjoint (hs (h.subset_right hx)) hx⟩

theorem smaller_right (h : CutPair S T U) : T.card < U.card := by
  obtain ⟨x,hx⟩ := h.left
  exact Finset.card_lt_card ⟨h.subset_right,fun ht =>
    Finset.disjoint_left.mp h.disjoint hx (ht (h.subset_left hx))⟩

theorem split (h : CutPair S T U) (ps : List (Piece V)) :
    Split (cut U ps) (cut S ps) (cut T ps) := by
  have hh := split_cut h.disjoint h.union_eq (cut_within U ps)
  rwa [cut_cut h.subset_left,cut_cut h.subset_right] at hh

theorem edges_le (h : CutPair S T U) (ps qs : List (Piece V)) {g : V × V → ℚ}
    (hg : ∀ e, 0 ≤ g e) :
    toll g (edges (cut S ps) (cut S qs)) + toll g (edges (cut T ps) (cut T qs)) ≤
      toll g (edges (cut U ps) (cut U qs)) := by
  simp only [edges,toll_append]
  rw [add_add_add_comm]
  exact add_le_add ((h.split ps).toll_le hg) ((h.split qs).toll_le hg)

end CutPair
end ATSP.Reduction
