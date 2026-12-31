/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Colors
import Mathlib.Data.Finset.Max

/-! # Locating the first deletion of a marked image -/

@[expose] public section
namespace ATSP.Deletion
open Finset Attachment
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S}

structure Marked (F : Control f S) (W M : Finset V) : Prop where
  walk : WalkMarks f M
  child : colored Y W M
  reg : region Y W
  met : ¬Disjoint W M
  initial : ∀ v ∈ W, v ∈ S → v ∉ M
  earlier : ∀ i, ∀ v ∈ W, v ∈ ((f i).i :: (f i).l).toFinset → v ∈ M →
    ¬Disjoint W (f i).prior

theorem marked_of_open {Z : Finset V} (hr : region Y W) (hm : ¬Uniform M W)
    (hc : colored Y W M) (hs : Uniform M S) (h : WalkMarks f M)
    (hn : Z.Nonempty) (hw : Z ⊆ W) (hd : Disjoint Z M)
    (hi : Disjoint W S ∨ Z ⊆ S) (he : ∀ i, Disjoint W (f i).next ∨ Z ⊆ (f i).next) :
    Marked F W M := by
  obtain ⟨z,hz⟩ := hn
  have hz' := disjoint_left.mp hd hz
  refine ⟨h,hc,hr,?_,?_,?_⟩
  · intro hn
    exact hm fun i hi _ _ hmi => (disjoint_left.mp hn hi hmi).elim
  · intro v hv hv' hmv
    rcases hi with hi|hi
    · exact disjoint_left.mp hi hv hv'
    · exact hz' (hs _ hv' _ (hi hz) hmv)
  · intro i v hv hv' hmv hprior
    have hnext : z ∈ (f i).next :=
      ((he i).resolve_left (not_disjoint_iff.mpr ⟨v,hv,mem_union_right _ hv'⟩)) hz
    have hwalk := (mem_union.mp hnext).resolve_left (disjoint_left.mp hprior (hw hz))
    exact hz' (h i _ hv' _ hwalk hmv)

theorem marked (F : Control f S) (hm : ¬Uniform M univ) (hs : Uniform M S)
    (h : WalkMarks f M) :
    ∃ W, Marked F W M ∨ Marked F W (univ \ M) := by
  obtain ⟨W,hr,hw,hc⟩ := minimal_color Y hm
  have ne : W.Nonempty := by
    by_contra hn
    exact hw fun i hi => (hn ⟨i,hi⟩).elim
  obtain ⟨Z,hz,sub,h₀,hi,he⟩ := F.schedule.opening ne hs h
  refine ⟨W,?_⟩
  by_cases hd : Disjoint Z M
  · exact .inl (marked_of_open hr hw hc hs h hz sub hd hi he)
  have hc' : colored Y W (univ \ M) :=
    fun R hp hlt => uniform_flip (hc R hp hlt)
  have hw' : ¬Uniform (univ \ M) W := fun hu => hw (by simpa using uniform_flip hu)
  obtain ⟨v,hv,hm⟩ := not_disjoint_iff.mp hd
  exact .inr (marked_of_open hr hw' hc' (uniform_flip hs) (fun i => uniform_flip (h i)) hz sub
    (disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 (h₀ v hv i hi hm)) hi he)

namespace Marked

def image (Y : Prices.Shore B → ℚ) (W : Finset V) (v : V) : Finset V :=
  W.filter fun u => u = v ∨ ∃ R, 0 < Y R ∧ R.val ⊂ W ∧ v ∈ R.val ∧ u ∈ R.val

/-- An image inherits its color from the minimality of W. -/
theorem color (m : Marked F W M) {v : V} (hv : v ∈ M) : image Y W v ⊆ M := by
  intro u hu
  rcases (mem_filter.mp hu).2 with rfl | ⟨R,hp,hsub,hv',hu'⟩
  · exact hv
  · exact m.child R hp hsub _ hv' _ hu' hv

theorem assigned (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {v : V} (hw : v ∈ W) (hv : v ∈ M) :
    ∃ i, F.W i = W ∧ v ∈ (f i).zone ∧ (f i).i ∈ M := by
  have hself : v ∈ image Y W v := mem_filter.mpr ⟨hw,.inl rfl⟩
  have hi : Disjoint (image Y W v) S := disjoint_left.mpr fun u hu hs =>
    m.initial _ (mem_filter.mp hu).1 hs (m.color hv hu)
  obtain ⟨i,hd,hn⟩ := F.schedule.first ⟨_,hself⟩ hi
  obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp hn
  have hwalk := (mem_union.mp hu').resolve_left (disjoint_left.mp hd hu)
  have hit := m.earlier i u (mem_filter.mp hu).1 hwalk (m.color hv hu)
  have hz := (f i).route.stays u (List.mem_toFinset.mp hwalk)
  have hpay : W ∈ retained Y (f i).prior := by
    rcases m.reg with rfl|⟨R,hp,rfl⟩
    · exact mem_retained.mpr (.inl rfl)
    · exact mem_retained.mpr (.inr ⟨R,hp,hit,rfl⟩)
  have hzv : v ∈ (f i).zone := by
    rcases (mem_filter.mp hu).2 with rfl | ⟨R,hp,hsub,hv',hu'⟩
    · exact hz
    have sub : R.val ⊆ image Y W v := fun j hj =>
      mem_filter.mpr ⟨hsub.1 hj,.inr ⟨R,hp,hsub,hv',hj⟩⟩
    exact (f i).block.whole sys hp (Disjoint.mono_left sub hd)
      (not_disjoint_iff.mpr ⟨u,hz,hu'⟩) hv'
  have zone : (f i).zone ⊆ W := by
    rcases m.reg with rfl | ⟨R,hp,rfl⟩
    · exact subset_univ _
    · exact fun j hj => (f i).block.uniform R hp hit _ hzv j hj hw
  have own := F.owner i
  have sub := own.2.2 W hpay zone
  refine ⟨i,Subset.antisymm sub ?_,hzv,m.walk i _ hwalk _ (by simp) (m.color hv hu)⟩
  by_contra he
  rcases mem_retained.mp own.1 with hfull|⟨R,hp,hn,hr⟩
  · exact he (hfull.symm ▸ subset_univ W)
  · apply hn
    refine Disjoint.mono_left ?_ hd
    intro j hj
    have hs : R.val ⊂ W := hr.symm ▸ (show F.W i ⊂ W from ⟨sub,he⟩)
    exact mem_filter.mpr ⟨hs.1 hj,.inr ⟨R,hp,hs,hr.symm ▸ own.2.1 hzv,hj⟩⟩

end Marked
end ATSP.Deletion
