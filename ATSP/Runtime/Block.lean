/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Reach
public import ATSP.Runtime.PricePool

/-! # Constructing a maximal deletion block from a compact price table -/

@[expose] public section
namespace ATSP.Runtime.Reach
open Finset Deletion Prices Prices.Compact

variable {V : Type*} [Fintype V] [DecidableEq V] {B S : Finset V}
    {x : Amount V} {s : V} {Y : Shore B → ℚ}

def Active (A : Finset (Finset V)) (Y : Shore B → ℚ) : Prop :=
  ∀ T, T ∈ A ↔ ∃ R : Shore B, R.val = T ∧ 0 < Y R

def active (p : Point V) (B : Finset V) :=
  (pool p).filter (fun T => 0 < if h : T.Nonempty ∧ Disjoint T B then prices p B ⟨T,h⟩ else 0)

theorem active_spec (p : Point V) (B : Finset V) :
    (active p B).card ≤ Fintype.card V ^ 2 ∧ Active (active p B) (prices p B) := by
  refine ⟨(card_le_card (filter_subset _ _)).trans (pool_le p),fun T => ?_⟩
  rw [active,mem_filter]
  constructor
  · rintro ⟨_,h⟩
    split at h
    · next ht => exact ⟨⟨T,ht⟩,rfl,h⟩
    · exact (lt_irrefl _ h).elim
  · rintro ⟨R,rfl,h⟩
    rw [dite_eq_left R.property]
    exact ⟨priced_mem h.ne',h⟩

def cells (A : Finset (Finset V)) (S : Finset V) (s : V) :=
  -- Force a scan of the supplied shores, avoiding the finite type of all subsets.
  letI : DecidablePred (fun u : V => ∀ R ∈ A, ¬Disjoint R S → (u ∈ R ↔ s ∈ R)) :=
    fun _ => Finset.decidableDforallFinset
  (univ \ S).filter fun u => ∀ R ∈ A, ¬Disjoint R S → (u ∈ R ↔ s ∈ R)

def block (x : Amount V) (A : Finset (Finset V)) (S : Finset V) (s : V) :=
  scc x (cells A S s) s

theorem block_spec {A : Finset (Finset V)} (ha : Active A Y) (hs : s ∉ S) :
    Block x Y S (block x A S s) := by
  let _ : DecidablePred (fun u : V => ∀ R ∈ A, ¬Disjoint R S → (u ∈ R ↔ s ∈ R)) :=
    fun _ => Finset.decidableDforallFinset
  have hc : s ∈ cells A S s :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hs⟩,fun _ _ _ => Iff.rfl⟩
  have sub : block x A S s ⊆ cells A S s := inside hc
  refine ⟨⟨disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_filter.mp (sub h)).1).2,
    strong,?_⟩,⟨s,scc_mem⟩,?_⟩
  · intro R hp hn i hi j hj hi'
    have hR := (ha R.val).mpr ⟨R,rfl,hp⟩
    exact ((mem_filter.mp (sub hj)).2 _ hR hn).mpr (((mem_filter.mp (sub hi)).2 _ hR hn).mp hi')
  · intro U hU h
    have hu : s ∈ U := h scc_mem
    apply max hU.strong _ hu
    intro i hi
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hU.disjoint hi⟩,?_⟩
    intro T ht hn
    obtain ⟨R,rfl,hp⟩ := (ha T).mp ht
    exact ⟨hU.uniform R hp hn i hi s hu,hU.uniform R hp hn s hu i hi⟩

theorem deletion (x : Amount V) (p : Point V) (B : Finset V) (hs : s ∉ S) :
    Block x (prices p B) S (block x (active p B) S s) :=
  block_spec (active_spec p B).2 hs

end ATSP.Runtime.Reach
