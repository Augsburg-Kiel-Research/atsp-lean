/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Marked
import Mathlib.Data.Finset.Max

/-! # The exposed blocks of a least nonconstant region

Ignore the high gates whose middle walk is unmarked. Stop at a marked
high gate or at any low gate. The resulting disjoint blocks cover all
marked vertices of the region. All earlier interventions on a boundary
end within this region must be high gates with unmarked walks. -/

@[expose] public section
namespace ATSP.Deletion
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

def Halt (F : Control f S) (W M : Finset V) (i : Fin n) : Prop :=
  F.W i = W ∧ F.Active i ∧ (F.e i < 1/2 ∨ (f i).i ∈ M)

def Exposed (F : Control f S) (W M : Finset V) (i : Fin n) : Prop :=
  Halt F W M i ∧ ∀ j, F.Above j i → ¬Halt F W M j

theorem Exposed.ignore (hi : Exposed F W M i) (h : F.Above j i) :
    F.Active j ∧ 1/2 ≤ F.e j ∧ (f j).i ∉ M := by
  have act : F.Active j := fun k hk => hi.1.2.1 k (F.trans hk h)
  exact ⟨act,hi.1.2.1 _ h,fun hm => hi.2 j h ⟨h.2.1.trans hi.1.1,act,.inr hm⟩⟩

theorem above_of_overlap (hi : F.W i = W) (hj : F.W j = W) (lt : i < j)
    (h : ¬Disjoint (f i).zone (f j).zone) : F.Above i j :=
  ⟨lt,hi.trans hj.symm,(f i).block.later (f j).block.toCell
    ((f i).progress.1.trans (F.schedule.order lt)) h⟩

theorem Exposed.disjoint (hi : Exposed F W M i) (hj : Exposed F W M j) (hne : i ≠ j) :
    Disjoint (f i).zone (f j).zone := by
  by_contra hd
  rcases lt_or_gt_of_ne hne with lt|lt
  · exact hj.2 _ (above_of_overlap hi.1.1 hj.1.1 lt hd) hi.1
  · exact hi.2 _ (above_of_overlap hj.1.1 hi.1.1 lt (fun hh => hd hh.symm)) hj.1

theorem Exposed.in_live (hi : Exposed F W M i) : (f i).zone ⊆ live Y W (f i).prior := by
  rw [← hi.1.1]
  exact (F.owner i).subset (f i).block.toCell

theorem Marked.cover (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {v : V} (hw : v ∈ W) (hv : v ∈ M) : ∃ i, Exposed F W M i ∧ v ∈ (f i).zone := by
  classical
  obtain ⟨j,hj,hz,hm⟩ := m.assigned sys hw hv
  let L := univ.filter (fun i => Halt F W M i ∧ v ∈ (f i).zone)
  have hn : L.Nonempty := by
    by_cases ha : F.Active j
    · exact ⟨j,mem_filter.mpr ⟨mem_univ _,⟨hj,ha,.inr hm⟩,hz⟩⟩
    obtain ⟨k,hk,hl⟩ := F.earlier ha
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,⟨hk.2.1.trans hj,hl.1,.inl hl.2⟩,hk.2.2 hz⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image L Fin.val hn
  obtain ⟨ht,hv⟩ := (mem_filter.mp hi).2
  exact ⟨i,⟨ht,fun k hk hm => hk.1.not_ge
    (hmin k (mem_filter.mpr ⟨mem_univ _,hm,hk.2.2 hv⟩))⟩,hv⟩

open scoped Classical
noncomputable def exposedSet (F : Control f S) (W M : Finset V) : Finset V :=
  univ.filter fun v => ∃ i, Exposed F W M i ∧ v ∈ (f i).zone

theorem Exposed.covered (hi : Exposed F W M i) : (f i).zone ⊆ exposedSet F W M :=
  fun _ hv => mem_filter.mpr ⟨mem_univ _,i,hi,hv⟩

theorem Exposed.isolated (hi : Exposed F W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {D : Finset V} (hd : D ⊆ exposedSet F W M) (sc : Prices.Strong x D)
    (hm : ¬Disjoint (f i).zone D) : D ⊆ (f i).zone := by
  let I := univ.filter (fun j => Exposed F W M j ∧ ¬Disjoint (f j).zone D)
  obtain ⟨j,hj,hmin⟩ := exists_min_image I Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hm⟩⟩
  obtain ⟨hj,hn⟩ := (mem_filter.mp hj).2
  have hD : D ⊆ live Y W (f j).prior := by
    intro v hv
    obtain ⟨k,hk,hv'⟩ := (mem_filter.mp (hd hv)).2
    have le : j ≤ k := hmin k (mem_filter.mpr
      ⟨mem_univ _,hk,not_disjoint_iff.mpr ⟨v,hv',hv⟩⟩)
    rcases le.eq_or_lt with rfl|lt
    · exact hk.in_live hv'
    exact live_anti _ _ ((f j).progress.1.trans (F.schedule.order lt)) (hk.in_live hv')
  have sub := (F.owner j).component (f j).block sys (hj.1.1.symm ▸ hD) sc hn
  by_cases eq : i = j
  · exact eq.symm ▸ sub
  exact False.elim (hm (Disjoint.mono_right sub (hi.disjoint hj eq)))

end ATSP.Deletion
