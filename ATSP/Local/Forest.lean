/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Patch
import Mathlib.Data.Finset.Max

/-! # Simultaneous adjustments for all regions and subtrees

An adjustment below a node changes no label at its boundary. Two
first potentially low nodes in one region have disjoint zones. Thus
all the middle-walk choices for first nodes survive the adjustments.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank Subtree

variable {V : Type*} [DecidableEq V] [Fintype V] {B S W : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {F : Control f S} {i j : Fin n}

def First (F : Control f S) (i : Fin n) : Prop :=
  Clear F i ∧ ¬High x (F.lower i) (f i).zone

theorem ancestor (wi : F.W i = W) (wj : F.W j = W) (lt : i < j)
    (over : ¬ Disjoint (f i).zone (f j).zone) : F.Above i j :=
  ⟨lt,wi.trans wj.symm,(f i).block.later (f j).block.toCell
    ((f i).progress.1.trans (F.schedule.order lt)) over⟩

theorem First.disjoint (hi : First F i) (hj : First F j) (eq : F.W i = F.W j) (ne : i ≠ j) :
    Disjoint (f i).zone (f j).zone := by
  by_contra hn
  rcases ne.lt_or_gt with lt|lt
  · exact hi.2 (hj.1 i (ancestor eq rfl lt hn))
  · exact hj.2 (hi.1 j (ancestor eq.symm rfl lt fun h => hn h.symm))

theorem first_ancestor (h : ¬Clear F i) : ∃ j, First F j ∧ F.Above j i := by
  classical
  unfold Clear at h
  push Not at h
  obtain ⟨j,hj,hl⟩ := h
  obtain ⟨k,hk,hmin⟩ := exists_min_image
    (univ.filter fun k => F.Above k i ∧ ¬ High x (F.lower k) (f k).zone) Fin.val
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hl⟩⟩
  obtain ⟨ha,hb⟩ := (mem_filter.mp hk).2
  refine ⟨k,⟨?_,hb⟩,ha⟩
  intro l hl
  by_contra hn
  exact hl.1.not_ge (hmin l (mem_filter.mpr ⟨mem_univ _,F.trans hl ha,hn⟩))

variable (F) (W)

theorem patch_region (J : Finset (Fin n)) (hj : ∀ i ∈ J, F.W i = W ∧ First F i) :
    ∃ u, Split (level W) (ActiveSet f W) x u ∧
      (∀ a, (∀ i ∈ J, ¬ inside (f i).zone a) → u a = F.φ W a) ∧
      ∀ i ∈ J, Protected (f i).zone x (F.φ W) u := by
  induction J using Finset.induction_on with
  | empty => exact ⟨_,F.split W,fun _ _ => rfl,by simp⟩
  | @insert i J hnot ih =>
    obtain ⟨wi,hi⟩ := hj i (mem_insert_self _ _)
    have rest (j) (h : j ∈ J) := hj j (mem_insert_of_mem h)
    obtain ⟨ψ,sp,same,g⟩ := ih rest
    have sep (j) (h : j ∈ J) : Disjoint (f i).zone (f j).zone :=
      hi.disjoint (rest j h).2 (wi.trans (rest j h).1.symm) fun eq => hnot (eq ▸ h)
    have hb : Boundary (f i).zone ψ (F.φ W) := by
      intro a ha
      apply same
      intro j h
      rintro ⟨hl,hr⟩
      exact ha ⟨fun h' => False.elim (disjoint_left.mp (sep j h) h' hl),
        fun h' => False.elim (disjoint_left.mp (sep j h) h' hr)⟩
    have ho : Owner Y (f i).prior (f i).zone W := wi ▸ F.owner i
    have rank (v) (hv : v ∈ (f i).zone) : level W v = 1 := ite_eq_left (ho.2.1 hv)
    obtain ⟨u,su,stable,low⟩ := patch F.feasible sp (f i).block.inhabited (F.proper i)
      (active_subset ho) (fun _ hv _ hw => (rank _ hv).trans (rank _ hw).symm) hb
    refine ⟨u,su,fun a ha => (stable a (ha i (mem_insert_self _ _))).trans
      (same a fun j h => ha j (mem_insert_of_mem h)),?_⟩
    intro j h
    rcases mem_insert.mp h with rfl|h
    · exact low
    · exact (g j h).transfer stable (sep j h).symm

/-- Only boundary values enter the choice of a first-node walk. -/
theorem patched_region :
    ∃ u, Split (level W) (ActiveSet f W) x u ∧
      (∀ i, F.W i = W → Clear F i → Boundary (f i).zone u (F.φ W)) ∧
      ∀ i, F.W i = W → First F i → Protected (f i).zone x (F.φ W) u := by
  classical
  let J := univ.filter (fun i => F.W i = W ∧ First F i)
  obtain ⟨u,sp,same,g⟩ := patch_region W F J fun _ h => (mem_filter.mp h).2
  refine ⟨u,sp,?_,fun i hi h => g i (mem_filter.mpr ⟨mem_univ _,hi,h⟩)⟩
  intro i wi hi a ha
  apply same
  intro j hj
  obtain ⟨wj,hj⟩ := (mem_filter.mp hj).2
  rintro ⟨hl,hr⟩
  have over : ¬ Disjoint (f i).zone (f j).zone := by
    intro hd
    exact ha ⟨fun h => False.elim (disjoint_left.mp hd h hl),
      fun h => False.elim (disjoint_left.mp hd h hr)⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · have sub := (ancestor wi wj lt over).2.2
    exact ha ⟨fun _ => sub hr,fun _ => sub hl⟩
  · subst i
    exact ha ⟨fun _ => hr,fun _ => hl⟩
  · exact hj.2 (hi j (ancestor wj wi lt fun hd => over hd.symm))

/-- If either orientation is low at a first node, the opposite
orientation is high throughout the subtree. -/
def Stable (F : Control f S) : Prop :=
  ∀ i, First F i → Protected (f i).zone x (F.lower i) (F.lower i)

theorem adjust :
    ∃ G : Control f S, G.W = F.W ∧ Stable G ∧ (∀ i, Clear F i ↔ Clear G i) ∧
      ∀ i, Clear F i → Boundary (f i).zone (F.lower i) (G.lower i) := by
  choose ψ sp same low using (fun D => patched_region D F)
  let G : Control f S := ⟨F.schedule,F.nonempty,F.feasible,F.W,F.owner,ψ,sp⟩
  have above (i j) : F.Above i j ↔ G.Above i j := Iff.rfl
  have hb (i) (hi : Clear F i) : Boundary (f i).zone (G.lower i) (F.lower i) :=
    same _ _ rfl hi
  have eq (i) : Clear F i ↔ Clear G i := by
    constructor
    · intro hi j hj
      have ha := (above _ _).mpr hj
      exact (hb j (fun k hk => hi k (F.trans hk ha))).high.mpr (hi j ha)
    · intro hi j hj
      by_cases hj' : Clear F j
      · exact (hb j hj').high.mp (hi j ((above _ _).mp hj))
      obtain ⟨k,hk,hkj⟩ := first_ancestor hj'
      exact False.elim (hk.2 ((hb k hk.1).high.mp
        (hi k ((above _ _).mp (F.trans hkj hj)))))
  refine ⟨G,rfl,?_,eq,fun i hi a ha => (hb i hi a ha).symm⟩
  intro i hi
  have hc := (eq i).mpr hi.1
  have hf : First F i := ⟨hc,fun he => hi.2 ((hb i hc).high.mpr he)⟩
  have hl : Protected (f i).zone x (F.lower i) (G.lower i) := low _ i rfl hf
  exact ⟨fun he => hl.1 ((hb i hc).exit.symm.trans_lt he),
    fun he => hl.2 (((hb i hc).opposed x).exit.symm.trans_lt he)⟩

end ATSP.Local
