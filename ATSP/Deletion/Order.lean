/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Frontier
import Mathlib.Data.Finset.Max

/-! # Ordering the exposed blocks

Count all vertices that can reach a given vertex in the induced graph.
This count is constant on a strong component and strictly increases along
each arc going to a different component. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Relation
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M U : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {u v : V}

abbrev reach (x : Amount V) (U : Finset V) :=
  ReflTransGen (fun i j => i ∈ U ∧ j ∈ U ∧ 0 < x (i,j))

open scoped Classical
noncomputable def past (x : Amount V) (U : Finset V) (v : V) :=
  U.filter fun i => reach x U i v

omit [DecidableEq V] [Fintype V] in
theorem past_sub (h : reach x U u v) : past x U u ⊆ past x U v := by
  intro i hi
  obtain ⟨hi,hr⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hr.trans h⟩

omit [DecidableEq V] [Fintype V] in
theorem component {u v : V} (hu : u ∈ U) (hv : v ∈ U) (h : reach x U u v)
    (h' : reach x U v u) :
    ∃ D, D ⊆ U ∧ Prices.Strong x D ∧ u ∈ D ∧ v ∈ D := by
  let D := U.filter (fun j => reach x U j u ∧ reach x U u j)
  refine ⟨D,filter_subset _ _,?_,mem_filter.mpr ⟨hu,.refl,.refl⟩,mem_filter.mpr ⟨hv,h',h⟩⟩
  intro i hi j hj
  have hr := (mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.2
  induction hr with
  | refl => exact .refl
  | @tail k j hik hkj ih =>
    have hk : k ∈ D := mem_filter.mpr ⟨hkj.1,
      ReflTransGen.head hkj (mem_filter.mp hj).2.1,(mem_filter.mp hi).2.2.trans hik⟩
    exact (ih hk).tail ⟨hk,hj,hkj.2.2⟩

omit [DecidableEq V] [Fintype V] in
theorem past_strict (hu : u ∈ U) (hv : v ∈ U) (ha : 0 < x (u,v))
    (h : ∀ D, D ⊆ U → Prices.Strong x D → u ∈ D → v ∉ D) :
    (past x U u).card < (past x U v).card := by
  have he : reach x U u v := .single ⟨hu,hv,ha⟩
  apply card_lt_card
  refine ⟨past_sub he,fun sub => ?_⟩
  have hr : reach x U v u := (mem_filter.mp (sub (mem_filter.mpr ⟨hv,.refl⟩))).2
  obtain ⟨D,hs,hc,hi,hj⟩ := component hu hv he hr
  exact h _ hs hc hi hj

noncomputable def height (F : Control f S) (W M : Finset V) (i : Fin n) :=
  (past x (exposedSet F W M) (f i).i).card

theorem Exposed.height_eq (hi : Exposed F W M i) (hu : u ∈ (f i).zone) :
    height F W M i = (past x (exposedSet F W M) u).card := by
  have hs := (f i).block.strong
  have ha := (f i).route.start
  exact congrArg Finset.card (Subset.antisymm (past_sub (grow hs ha hu hi.covered))
    (past_sub (grow hs hu ha hi.covered)))

theorem Exposed.rise (hi : Exposed F W M i) (hj : Exposed F W M j)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hu : u ∈ (f i).zone) (hv : v ∈ (f j).zone) (hne : v ∉ (f i).zone)
    (ha : 0 < x (u,v)) : height F W M i < height F W M j := by
  rw [hi.height_eq hu,hj.height_eq hv]
  refine past_strict (hi.covered hu) (hj.covered hv) ha ?_
  intro D hd hc h h'
  exact hne (hi.isolated sys hd hc (not_disjoint_iff.mpr ⟨_,hu,h⟩) h')

end ATSP.Deletion
