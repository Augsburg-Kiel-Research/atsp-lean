/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Routes
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Deletion on true vertices

Use the union S of all visits made so far. The regions already opened
are distinguished by membership in the priced shores meeting S. Choose a
maximal strong block of as-yet unvisited vertices with equal memberships.
An unvisited positive shore meeting such a block is wholly inside it.
-/

@[expose] public section
namespace ATSP.Deletion
open Finset Prices Cover.Interval
variable {V : Type*} [DecidableEq V] [Fintype V] {B S T U : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

omit [DecidableEq V] [Fintype V] in
theorem grow {u v : V} (hs : Strong x T) (hu : u ∈ T) (hv : v ∈ T) (ht : T ⊆ U) :
    Relation.ReflTransGen (fun i j => i ∈ U ∧ j ∈ U ∧ 0 < x (i,j)) u v := by
  apply Relation.ReflTransGen.mono (r := fun i j => i ∈ T ∧ j ∈ T ∧ 0 < x (i,j))
  · exact fun _ _ h => ⟨ht h.1,ht h.2.1,h.2.2⟩
  · exact hs u hu v hv

omit [Fintype V] in
theorem combine (hs : Strong x T) (ht : Strong x U) (hne : ¬Disjoint T U) :
    Strong x (T ∪ U) := by
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hne
  intro u hu v hv
  rcases mem_union.mp hu with h | h <;> rcases mem_union.mp hv with k | k
  · exact grow hs h k subset_union_left
  · exact (grow hs h ha subset_union_left).trans (grow ht hb k subset_union_right)
  · exact (grow ht h hb subset_union_right).trans (grow hs ha k subset_union_left)
  · exact grow ht h k subset_union_right

structure Cell (x : Amount V) (Y : Shore B → ℚ) (S T : Finset V) : Prop where
  disjoint : Disjoint T S
  strong : Strong x T
  uniform : ∀ R, 0 < Y R → ¬ Disjoint R.val S → ∀ i ∈ T, ∀ j ∈ T, i ∈ R.val → j ∈ R.val

structure Block (x : Amount V) (Y : Shore B → ℚ) (S T : Finset V) : Prop extends Cell x Y S T where
  inhabited : T.Nonempty
  maximal : ∀ U, Cell x Y S U → T ⊆ U → U ⊆ T

theorem exists_block (x : Amount V) (Y : Shore B → ℚ) (h : S ≠ univ) :
    ∃ T, Block x Y S T := by
  classical
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (show ¬univ ⊆ S from
    fun h' => h (Subset.antisymm (subset_univ S) h'))
  let F := univ.filter (fun T => i ∈ T ∧ Cell x Y S T)
  have he : {i} ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,disjoint_singleton_left.mpr
      (mem_sdiff.mp hi).2, ?_, ?_⟩
    · intro u hu v hv
      rw [mem_singleton.mp hu,mem_singleton.mp hv]
    · intro R _ _ u hu v hv
      rw [mem_singleton.mp hu,mem_singleton.mp hv]
      exact id
  obtain ⟨T,ht,hm⟩ := exists_max_image F Finset.card ⟨_,he⟩
  obtain ⟨hi,hc⟩ := (mem_filter.mp ht).2
  refine ⟨T,hc,⟨_,hi⟩,fun U hU hsub => ?_⟩
  exact (eq_of_subset_of_card_le hsub (hm U (mem_filter.mpr ⟨mem_univ _,hsub hi,hU⟩))) ▸
    Subset.rfl

theorem shore_cell (h : System 0 (arcCost c) x Y π) {R : Shore B} (hp : 0 < Y R)
    (hd : Disjoint R.val S) : Cell x Y S R.val := by
  refine ⟨hd,h.strong R hp,?_⟩
  intro Q hq hn i hi j hj hi'
  rcases h.laminar R Q hp hq with h₀ | h₀ | h₀
  · exact False.elim (disjoint_left.mp h₀ hi hi')
  · exact h₀ hj
  · exact False.elim (hn (Disjoint.mono_left h₀ hd))

omit [Fintype V] in
theorem joint (ht : Cell x Y S T) (hu : Cell x Y S U) (hd : ¬Disjoint T U) :
    Cell x Y S (T ∪ U) := by
  refine ⟨disjoint_union_left.mpr ⟨ht.disjoint,hu.disjoint⟩, combine ht.strong hu.strong hd,?_⟩
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hd
  intro R hp hn i hi j hj hi'
  have har : a ∈ R.val := (mem_union.mp hi).elim
    (fun h => ht.uniform R hp hn i h a ha hi') (fun h => hu.uniform R hp hn i h a hb hi')
  exact (mem_union.mp hj).elim
    (fun h => ht.uniform R hp hn a ha j h har) (fun h => hu.uniform R hp hn a hb j h har)

theorem Block.whole (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    {R : Shore B} (hp : 0 < Y R) (hd : Disjoint R.val S) (hm : ¬Disjoint T R.val) :
    R.val ⊆ T :=
  Subset.trans subset_union_right (ht.maximal _ (joint ht.toCell (shore_cell h hp hd) hm)
    subset_union_left)

theorem Block.nested (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π)
    {U : Finset V} (hu : U ∈ family Y) : Disjoint T U ∨ T ⊆ U ∨ U ⊆ T := by
  by_cases hd : Disjoint T U
  · exact .inl hd
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hd
  rcases mem_family.mp hu with ⟨R,hp,rfl⟩ | ⟨i,rfl⟩
  · by_cases hs : Disjoint R.val S
    · exact .inr (.inr (ht.whole h hp hs hd))
    · exact .inr (.inl (fun j hj => ht.uniform _ hp hs _ ha _ hj hb))
  · exact .inr (.inr (singleton_subset_iff.mpr ((mem_singleton.mp hb) ▸ ha)))

end ATSP.Deletion
