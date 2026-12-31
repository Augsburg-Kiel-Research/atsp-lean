/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Control
import Mathlib.Data.Finset.Max

/-! # The least region on which a closed cut is nonconstant

Take either side of the cut as marked. Every proper priced subregion of
a least nonconstant region has one color. Choose the side absent when the
region was opened. Every marked vertex then belongs to a deletion block
of this region, even if its own first visit came deeper inside a child. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Attachment
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W T M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y}

omit [Fintype V] in
theorem uniform_union (hs : Uniform M S) (ht : Uniform M T) (h : ¬Disjoint S T) :
    Uniform M (S ∪ T) := by
  obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp h
  intro i hi j hj hi'
  have hv' := (mem_union.mp hi).elim (fun h => hs _ h _ hv hi') (fun h => ht _ h _ hw hi')
  exact (mem_union.mp hj).elim (fun h => hs _ hv _ h hv') (fun h => ht _ hw _ h hv')

omit [DecidableEq V] [Fintype V] in
theorem uniform_restrict (hs : Uniform M S) (ht : T ⊆ S) : Uniform M T :=
  fun _ hi _ hj => hs _ (ht hi) _ (ht hj)

theorem uniform_flip (hs : Uniform M S) : Uniform (univ \ M) S := by
  intro i hi j hj hip
  exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hip).2 (hs _ hj _ hi h)⟩

def colored (Y : Prices.Shore B → ℚ) (W M : Finset V) : Prop :=
  ∀ R, 0 < Y R → R.val ⊂ W → Uniform M R.val

def region (Y : Prices.Shore B → ℚ) (W : Finset V) : Prop :=
  W = univ ∨ ∃ R, 0 < Y R ∧ R.val = W

omit [DecidableEq V] in
theorem minimal_color (Y : Prices.Shore B → ℚ) (hm : ¬Uniform M univ) :
    ∃ W, region Y W ∧ ¬Uniform M W ∧ colored Y W M := by
  classical
  let L := univ.filter (fun W => region Y W ∧ ¬Uniform M W)
  have hn : univ ∈ L := mem_filter.mpr ⟨mem_univ _,.inl rfl,hm⟩
  obtain ⟨W,hw,hl⟩ := exists_min_image L Finset.card ⟨_,hn⟩
  obtain ⟨hr,hm⟩ := (mem_filter.mp hw).2
  refine ⟨W,hr,hm,fun R hp hs => ?_⟩
  by_contra ht
  exact (card_lt_card hs).not_ge (hl _ (mem_filter.mpr ⟨mem_univ _,.inr ⟨R,hp,rfl⟩,ht⟩))

theorem Schedule.first (hf : Schedule x Y S f) (hw : W.Nonempty) (hd : Disjoint W S) :
    ∃ i, Disjoint W (f i).prior ∧ ¬ Disjoint W (f i).next := by
  induction hf with
  | done =>
    obtain ⟨v,hv⟩ := hw
    exact False.elim (disjoint_left.mp hd hv (mem_univ _))
  | step p _ ih =>
    by_cases h : Disjoint W p.next
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i.succ,by simpa only [Fin.cons_succ]⟩
    exact ⟨0,by simpa only [Fin.cons_zero] using And.intro hd h⟩

def WalkMarks (f : Fin n → Node x Y) (M : Finset V) :=
  ∀ i, Uniform M (((f i).i :: (f i).l).toFinset)

/-- The first visit is uniform, also if the region intersects the starting
seed. -/
theorem Schedule.opening (hf : Schedule x Y S f) (hw : W.Nonempty)
    (hs : Uniform M S) (h : WalkMarks f M) :
    ∃ Z, Z.Nonempty ∧ Z ⊆ W ∧ Uniform M Z ∧
      (Disjoint W S ∨ Z ⊆ S) ∧ ∀ i, Disjoint W (f i).next ∨ Z ⊆ (f i).next := by
  by_cases hd : Disjoint W S
  · obtain ⟨j,hj,hj'⟩ := hf.first hw hd
    refine ⟨W ∩ (f j).next,not_disjoint_iff_nonempty_inter.mp hj',inter_subset_left,?_,.inl hd,?_⟩
    · apply uniform_restrict (h j)
      intro v hv
      obtain ⟨hv,hm⟩ := mem_inter.mp hv
      exact (mem_union.mp hm).resolve_left (disjoint_left.mp hj hv)
    intro i
    rcases lt_trichotomy i j with hi|rfl|hi
    · exact .inl (Disjoint.mono_right (hf.order hi) hj)
    · exact .inr inter_subset_right
    · exact .inr (inter_subset_right.trans ((hf.order hi).trans (f i).progress.1))
  exact ⟨W ∩ S,not_disjoint_iff_nonempty_inter.mp hd,inter_subset_left,
    uniform_restrict hs inter_subset_right, .inr inter_subset_right,
    fun i => .inr (inter_subset_right.trans ((hf.subset i).trans (f i).progress.1))⟩

end ATSP.Deletion
