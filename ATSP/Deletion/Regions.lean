/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Schedule
public import ATSP.Deletion.Ranking
import Mathlib.Data.Finset.Max

/-! # Regions of a deletion order on true vertices

Open even a priced child already touched by the parent seed. Such a child
is designated from the start and its vertices are never deleted in the
parent. With this convention the only ranks needed inside one region
distinguish its interior from its exterior. A step belongs to the smallest
previously touched shore containing its zone, or to the whole graph. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Prices
variable {V : Type*} [DecidableEq V] [Fintype V] {B S T W D : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def Owner (Y : Shore B → ℚ) (S T W : Finset V) : Prop :=
  W ∈ retained Y S ∧ T ⊆ W ∧ ∀ D ∈ retained Y S, T ⊆ D → W ⊆ D

def live (Y : Shore B → ℚ) (W S : Finset V) : Finset V :=
  W.filter fun i => i ∉ S ∧ ∀ D ∈ retained Y S, D ⊂ W → i ∉ D

theorem mem_live {i : V} :
    i ∈ live Y W S ↔ i ∈ W ∧ i ∉ S ∧ ∀ D ∈ retained Y S, D ⊂ W → i ∉ D :=
  mem_filter

theorem retained_mono (Y : Shore B → ℚ) (hs : S ⊆ D) : retained Y S ⊆ retained Y D := by
  intro Q hQ
  rcases mem_retained.mp hQ with rfl | ⟨R,hp,hm,rfl⟩
  · exact mem_retained.mpr (.inl rfl)
  · exact mem_retained.mpr (.inr ⟨R,hp,fun hd => hm (Disjoint.mono_right hs hd),rfl⟩)

theorem live_anti (Y : Shore B → ℚ) (W : Finset V) (hs : S ⊆ D) :
    live Y W D ⊆ live Y W S := by
  intro i hi
  obtain ⟨hw,hd,h⟩ := mem_live.mp hi
  exact mem_live.mpr ⟨hw,fun h => hd (hs h),fun Q hQ => h Q (retained_mono Y hs hQ)⟩

theorem nested_retained (h : System 0 (arcCost c) x Y π)
    (hw : W ∈ retained Y S) (hd : D ∈ retained Y S) :
    Disjoint W D ∨ W ⊆ D ∨ D ⊆ W := by
  rcases mem_retained.mp hw with rfl | ⟨R,hp,_,rfl⟩
  · exact .inr (.inr (subset_univ _))
  rcases mem_retained.mp hd with rfl | ⟨Q,hq,_,rfl⟩
  · exact .inr (.inl (subset_univ _))
  exact h.laminar _ _ hp hq

theorem Block.owner (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π) :
    ∃! W, Owner Y S T W := by
  have hn : univ ∈ retained Y S := mem_retained.mpr (.inl rfl)
  obtain ⟨W,hw,hm⟩ := exists_min_image ((retained Y S).filter fun D => T ⊆ D)
    Finset.card ⟨univ,mem_filter.mpr ⟨hn,subset_univ _⟩⟩
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  have small (D) (hd : D ∈ retained Y S) (hs' : T ⊆ D) : W ⊆ D := by
    obtain ⟨i,hi⟩ := ht.inhabited
    rcases nested_retained h hw hd with hd'|hd'|hd'
    · exact False.elim (disjoint_left.mp hd' (hs hi) (hs' hi))
    · exact hd'
    · exact (eq_of_subset_of_card_le hd' (hm _ (mem_filter.mpr ⟨hd,hs'⟩))).symm.subset
  exact ⟨W,⟨hw,hs,small⟩,fun D hD =>
    Subset.antisymm (hD.2.2 W hw hs) (small D hD.1 hD.2.1)⟩

theorem Owner.subset (ho : Owner Y S T W) (ht : Cell x Y S T) : T ⊆ live Y W S := by
  intro i hi
  refine mem_live.mpr ⟨ho.2.1 hi,disjoint_left.mp ht.disjoint hi,?_⟩
  intro D hd hs hm
  refine hs.2 (ho.2.2 D hd ?_)
  rcases mem_retained.mp hd with rfl | ⟨R,hp,hn,rfl⟩
  · exact subset_univ _
  · exact fun j hj => ht.uniform R hp hn i hi j hj hm

theorem cell_of_live (h : System 0 (arcCost c) x Y π)
    (hw : W ∈ retained Y S) (hs : T ⊆ live Y W S) (ht : Strong x T) : Cell x Y S T := by
  refine ⟨disjoint_left.mpr fun i hi => (mem_live.mp (hs hi)).2.1,ht,?_⟩
  intro R hp hn i hi j hj hm
  have hr : R.val ∈ retained Y S := mem_retained.mpr (.inr ⟨R,hp,hn,rfl⟩)
  obtain ⟨hiw,_,hd⟩ := mem_live.mp (hs hi)
  have sub : W ⊆ R.val := by
    rcases nested_retained h hw hr with h₁|h₁|h₁
    · exact False.elim (disjoint_left.mp h₁ hiw hm)
    · exact h₁
    · by_contra hb
      exact hd _ hr ⟨h₁,hb⟩ hm
  exact sub (mem_live.mp (hs hj)).1

/-- Characterization as a maximal strong subset of the surviving region. -/
theorem Owner.component (ho : Owner Y S T W) (ht : Block x Y S T)
    (h : System 0 (arcCost c) x Y π) {U : Finset V} (hu : U ⊆ live Y W S)
    (hc : Strong x U) (hne : ¬Disjoint T U) : U ⊆ T :=
  Subset.trans subset_union_right (ht.maximal _
    (joint ht.toCell (cell_of_live h ho.1 hu hc) hne) subset_union_left)

omit [Fintype V] in
/-- A later deletion zone meeting a former one is wholly contained in it.
No split, improving perturbation or orientation enters this conclusion. -/
theorem Block.later (ht : Block x Y S T) {U : Finset V} (hu : Cell x Y D U)
    (hs : S ⊆ D) (hne : ¬Disjoint T U) : U ⊆ T := by
  have h : Cell x Y S U := ⟨Disjoint.mono_right hs hu.disjoint,hu.strong,
    fun R hp hn => hu.uniform _ hp (fun hd => hn (Disjoint.mono_right hs hd))⟩
  exact Subset.trans subset_union_right (ht.maximal _ (joint ht.toCell h hne) subset_union_left)

end ATSP.Deletion
