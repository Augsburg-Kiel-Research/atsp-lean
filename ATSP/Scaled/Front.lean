/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Policy
import Mathlib.Data.Finset.Max

/-! # Exposing blocks with an arbitrary low threshold -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

variable {H : Fin n → Prop} {u v : V}

theorem dormant (h : ¬Awake F H j) : ∃ i, F.Above i j ∧ Awake F H i ∧ H i := by
  classical
  unfold Awake at h
  push Not at h
  obtain ⟨i,hi,hlt⟩ := h
  obtain ⟨k,hk,hmin⟩ := exists_min_image
    (univ.filter fun k => F.Above k j ∧ H k) Fin.val
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hlt⟩⟩
  obtain ⟨ha,hb⟩ := (mem_filter.mp hk).2
  exact ⟨k,ha,fun p hp h' => hp.1.not_ge
    (hmin p (mem_filter.mpr ⟨mem_univ _,F.trans hp ha,h'⟩)),hb⟩

def Halt (F : Control f S) (H : Fin n → Prop) (W M : Finset V) (i : Fin n) : Prop :=
  F.W i = W ∧ Awake F H i ∧ (H i ∨ (f i).i ∈ M)

def Exposed (F : Control f S) (H : Fin n → Prop) (W M : Finset V) (i : Fin n) : Prop :=
  Halt F H W M i ∧ ∀ j, F.Above j i → ¬Halt F H W M j

theorem Exposed.ignore (hi : Exposed F H W M i) (h : F.Above j i) :
    Awake F H j ∧ ¬H j ∧ (f j).i ∉ M := by
  have act : Awake F H j := fun k hk => hi.1.2.1 k (F.trans hk h)
  exact ⟨act,hi.1.2.1 _ h,fun hm => hi.2 j h ⟨h.2.1.trans hi.1.1,act,.inr hm⟩⟩

theorem Exposed.disjoint (hi : Exposed F H W M i) (hj : Exposed F H W M j) (hne : i ≠ j) :
    Disjoint (f i).zone (f j).zone := by
  by_contra hd
  rcases lt_or_gt_of_ne hne with lt|lt
  · exact hj.2 _ (above_of_overlap hi.1.1 hj.1.1 lt hd) hi.1
  · exact hi.2 _ (above_of_overlap hj.1.1 hi.1.1 lt (fun hh => hd hh.symm)) hj.1

theorem Exposed.in_live (hi : Exposed F H W M i) : (f i).zone ⊆ live Y W (f i).prior := by
  rw [← hi.1.1]
  exact (F.owner i).subset (f i).block.toCell

theorem covers (H : Fin n → Prop) (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {v : V} (hw : v ∈ W) (hv : v ∈ M) : ∃ i, Exposed F H W M i ∧ v ∈ (f i).zone := by
  classical
  obtain ⟨j,hj,hz,hm⟩ := m.assigned sys hw hv
  let L := univ.filter (fun i => Halt F H W M i ∧ v ∈ (f i).zone)
  have hn : L.Nonempty := by
    by_cases ha : Awake F H j
    · exact ⟨j,mem_filter.mpr ⟨mem_univ _,⟨hj,ha,.inr hm⟩,hz⟩⟩
    obtain ⟨k,hk,hl⟩ := dormant ha
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,⟨hk.2.1.trans hj,hl.1,.inl hl.2⟩,hk.2.2 hz⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image L Fin.val hn
  obtain ⟨ht,hv⟩ := (mem_filter.mp hi).2
  exact ⟨i,⟨ht,fun k hk hm => hk.1.not_ge
    (hmin k (mem_filter.mpr ⟨mem_univ _,hm,hk.2.2 hv⟩))⟩,hv⟩

open scoped Classical
noncomputable def exposedSet (F : Control f S) (H : Fin n → Prop) (W M : Finset V) : Finset V :=
  univ.filter fun v => ∃ i, Exposed F H W M i ∧ v ∈ (f i).zone

theorem Exposed.covered (hi : Exposed F H W M i) : (f i).zone ⊆ exposedSet F H W M :=
  fun _ hv => mem_filter.mpr ⟨mem_univ _,i,hi,hv⟩

theorem Exposed.isolated (hi : Exposed F H W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {D : Finset V} (hd : D ⊆ exposedSet F H W M) (sc : Prices.Strong x D)
    (hm : ¬Disjoint (f i).zone D) : D ⊆ (f i).zone := by
  let I := univ.filter (fun j => Exposed F H W M j ∧ ¬Disjoint (f j).zone D)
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

noncomputable def height (F : Control f S) (H : Fin n → Prop) (W M : Finset V) (i : Fin n) :=
  (past x (exposedSet F H W M) (f i).i).card

theorem Exposed.height_eq (hi : Exposed F H W M i) (hu : u ∈ (f i).zone) :
    height F H W M i = (past x (exposedSet F H W M) u).card := by
  have hs := (f i).block.strong
  have ha := (f i).route.start
  exact congrArg Finset.card (Subset.antisymm (past_sub (grow hs ha hu hi.covered))
    (past_sub (grow hs hu ha hi.covered)))

theorem Exposed.rise (hi : Exposed F H W M i) (hj : Exposed F H W M j)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hu : u ∈ (f i).zone) (hv : v ∈ (f j).zone) (hne : v ∉ (f i).zone)
    (ha : 0 < x (u,v)) : height F H W M i < height F H W M j := by
  rw [hi.height_eq hu,hj.height_eq hv]
  refine past_strict (hi.covered hu) (hj.covered hv) ha ?_
  intro D hd hc h h'
  exact hne (hi.isolated sys hd hc (not_disjoint_iff.mpr ⟨_,hu,h⟩) h')

theorem Exposed.ignore_cut (hi : Exposed F H W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (lt : j < i) (hu : u ∈ (f i).zone) (hu' : u ∈ (f j).zone)
    (hv : v ∈ W) (hv' : v ∉ (f j).zone) :
    Awake F H j ∧ ¬H j ∧ (f j).i ∉ M :=
  hi.ignore (F.intervention sys lt hu hu' (hi.1.1.symm ▸ hv) hv')

end ATSP.Scaled
