/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Order

/-! # Earlier selections on the outside of a gate

If an earlier node can cut an arc internal to W at an end in the current
block, its region must be W. A proper ancestor region could only act on
one end of an arc crossing W. -/

@[expose] public section
namespace ATSP.Deletion
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {u v : V}

theorem Control.intervention (F : Control f S) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (lt : j < i) (hu : u ∈ (f i).zone) (hu' : u ∈ (f j).zone)
    (hv : v ∈ F.W i) (hv' : v ∉ (f j).zone) : F.Above j i := by
  have sub := (f j).block.later (f i).block.toCell
    ((f j).progress.1.trans (F.schedule.order lt)) (not_disjoint_iff.mpr ⟨u,hu',hu⟩)
  have pay : F.W i ∈ retained Y (f j).prior := by
    rcases mem_retained.mp (F.owner i).1 with h|⟨R,hp,_,hr⟩
    · exact mem_retained.mpr (.inl h)
    have hne : ¬Disjoint R.val (f j).prior := by
      intro hd
      have hu'' : u ∈ R.val := hr.symm ▸ (F.owner i).2.1 hu
      exact hv' ((f j).block.whole sys hp hd (not_disjoint_iff.mpr ⟨u,hu',hu''⟩) (hr.symm ▸ hv))
    exact mem_retained.mpr (.inr ⟨R,hp,hne,hr⟩)
  have zone : (f j).zone ⊆ F.W i := by
    rcases mem_retained.mp pay with h|⟨R,hp,hn,hr⟩
    · rw [h]; exact subset_univ _
    · rw [← hr]
      exact fun a ha => (f j).block.uniform R hp hn u hu' a ha (hr.symm ▸ (F.owner i).2.1 hu)
  have hs := (f j).progress.1.trans (F.schedule.order lt)
  have le := (F.owner i).2.2 (F.W j) (retained_mono Y hs (F.owner j).1)
    (sub.trans (F.owner j).2.1)
  exact ⟨lt,Subset.antisymm ((F.owner j).2.2 _ pay zone) le,sub⟩

theorem Exposed.ignore_cut (hi : Exposed F W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (lt : j < i) (hu : u ∈ (f i).zone) (hu' : u ∈ (f j).zone)
    (hv : v ∈ W) (hv' : v ∉ (f j).zone) :
    F.Active j ∧ 1/2 ≤ F.e j ∧ (f j).i ∉ M :=
  hi.ignore (F.intervention sys lt hu hu' (hi.1.1.symm ▸ hv) hv')

theorem Control.no_lower_exit (F : Control f S) (hw : F.W i = W)
    (hu : u ∈ (f i).zone) (hy : 0 < F.lower i (u,v)) : v ∈ W := by
  by_contra hn
  have ht := (F.owner i).2.1 hu
  have hl : level (F.W i) v < level (F.W i) u := by
    simp [level,ht,show v ∉ F.W i from hw.symm ▸ hn]
  exact hy.ne' ((F.split _).decreasing u v hl)

theorem Control.no_upper_entry (F : Control f S) (hw : F.W i = W)
    (hv : v ∈ (f i).zone) (hy : F.lower i (u,v) < x (u,v)) : u ∈ W := by
  by_contra hn
  have ht := (F.owner i).2.1 hv
  have hl : level (F.W i) u < level (F.W i) v := by
    simp [level,ht,show u ∉ F.W i from hw.symm ▸ hn]
  exact hy.ne ((F.split _).increasing u v hl)

end ATSP.Deletion
