/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactRequest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Deterministic assembly of the independent subtree solutions

The correction for an arc is nonzero for at most one query in its
region. All divergences stay fixed, and each required reverse exit is
computed from the answer for its own block.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Deletion Rank Local

variable {V : Type*} [DecidableEq V] [Fintype V] {B S W : Finset V} {x : Amount V}
    {Y : Prices.Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {F : Control f S} {i j : Fin n} {z : Fin n → Col V → ℚ}

def group (F : Control f S) (W : Finset V) := (queries F).filter (fun i => F.W i = W)

theorem mem_group : i ∈ group F W ↔ First F i ∧ F.W i = W := by
  simp [group,queries]

def joint (F : Control f S) (z : Fin n → Col V → ℚ) (W : Finset V) : Amount V :=
  fun a => F.φ W a + ∑ i ∈ group F W, (changeTo F z i a - F.lower i a)

namespace Answers
variable (h : Answers F z)
include h

theorem data (hi : i ∈ group F W) :
    Subtree.Fixed (f i).zone x (F.lower i) (changeTo F z i) ∧
    Split (level W) (ActiveSet f W) x (changeTo F z i) ∧
    Protected (f i).zone x (F.lower i) (changeTo F z i) := by
  obtain ⟨hh,rfl⟩ := mem_group.mp hi
  exact (one_query hh).2 _ (h i (mem_filter.mp hi).1)

theorem outside (a : Arc V) (ha : ∀ i ∈ group F W, ¬Subtree.inside (f i).zone a) :
    joint F z W a = F.φ W a := by
  rw [joint,sum_eq_zero,add_zero]
  exact fun i hi => sub_eq_zero.mpr ((h.data hi).1.same a (ha i hi))

theorem touching (hi : i ∈ group F W) (a : Arc V)
    (ha : a.1 ∈ (f i).zone ∨ a.2 ∈ (f i).zone) :
    joint F z W a = changeTo F z i a := by
  obtain ⟨fi,wi⟩ := mem_group.mp hi
  rw [joint,sum_eq_single_of_mem i hi]
  · rw [Control.lower,wi,add_sub_cancel]
  intro j hj ne
  obtain ⟨fj,wj⟩ := mem_group.mp hj
  have hd := disjoint_left.mp (fi.disjoint fj (wi.trans wj.symm) ne.symm)
  exact sub_eq_zero.mpr ((h.data hj).1.same a fun hin =>
    ha.elim (fun h => hd h hin.1) (fun h => hd h hin.2))

theorem origin (W : Finset V) (a : Arc V) :
    joint F z W a = F.φ W a ∨ ∃ i ∈ group F W, joint F z W a = changeTo F z i a := by
  by_cases hs : ∃ i ∈ group F W, Subtree.inside (f i).zone a
  · obtain ⟨i,hi,ha⟩ := hs
    exact .inr ⟨i,hi,h.touching hi a (.inl ha.1)⟩
  exact .inl (h.outside _ (fun i hi ha => hs ⟨i,hi,ha⟩))

theorem divergence (W : Finset V) (v : V) :
    div (joint F z W) v = div (F.φ W) v := by
  have eq : div (joint F z W) v =
      div (F.φ W) v + ∑ i ∈ group F W, (div (changeTo F z i) v - div (F.lower i) v) := by
    simp only [div,joint,sum_add_distrib]
    rw [sum_comm (t := group F W) (f := fun j i => changeTo F z i (v,j) - F.lower i (v,j)),
      sum_comm (t := group F W) (f := fun j i => changeTo F z i (j,v) - F.lower i (j,v))]
    simp only [sum_sub_distrib]
    ring
  rw [eq,sum_eq_zero,add_zero]
  exact fun i hi => sub_eq_zero.mpr ((h.data hi).1.balance v)

theorem split (W : Finset V) : Split (level W) (ActiveSet f W) x (joint F z W) := by
  have sp := F.split W
  refine ⟨fun a => ?_,fun a => ?_,fun u v he => ?_,fun u v he => ?_,fun v hv => ?_⟩
  · rcases h.origin W a with e|⟨i,hi,e⟩
    · exact (sp.nonneg a).trans_eq e.symm
    · exact ((h.data hi).1.lower a).trans_eq e.symm
  · rcases h.origin W a with e|⟨i,hi,e⟩
    · exact e.trans_le (sp.le a)
    · exact e.trans_le ((h.data hi).1.upper a)
  · rcases h.origin W (u,v) with e|⟨i,hi,e⟩
    · exact e.trans (sp.increasing u v he)
    · exact e.trans ((h.data hi).2.1.increasing u v he)
  · rcases h.origin W (u,v) with e|⟨i,hi,e⟩
    · exact e.trans (sp.decreasing u v he)
    · exact e.trans ((h.data hi).2.1.decreasing u v he)
  · exact (sp.divergence v hv).trans_eq (h.divergence W v).symm

theorem protected_block (hi : First F i) :
    Protected (f i).zone x (F.lower i) (joint F z (F.W i)) := by
  have hg := mem_group.mpr (show First F i ∧ F.W i = F.W i from ⟨hi,rfl⟩)
  have he (D : Subtree.Part (f i).zone) :
      Boundary D.val (joint F z (F.W i)) (changeTo F z i) := by
    intro a ha
    apply h.touching hg
    by_cases h₁ : a.1 ∈ D.val
    · exact .inl (D.property.2 h₁)
    · exact .inr (D.property.2 (of_not_not fun h₂ => ha (iff_of_false h₁ h₂)))
  have hb := (h.data hg).2.2
  exact ⟨fun hl D => (hb.1 hl D).trans_eq ((he D).opposed x).exit.symm,
    fun hl D => (hb.2 hl D).trans_eq (he D).exit.symm⟩

theorem boundary (hi : Clear F i) :
    Boundary (f i).zone (joint F z (F.W i)) (F.lower i) := by
  intro a ha
  apply h.outside
  intro j hj
  obtain ⟨fj,wj⟩ := mem_group.mp hj
  rintro ⟨hl,hr⟩
  have over : ¬ Disjoint (f i).zone (f j).zone := by
    intro hd
    exact ha ⟨fun h => False.elim (disjoint_left.mp hd h hl),
      fun h => False.elim (disjoint_left.mp hd h hr)⟩
  rcases lt_trichotomy i j with lt|eq|lt
  · have sub := (ancestor rfl wj lt over).2.2
    exact ha ⟨fun _ => sub hr,fun _ => sub hl⟩
  · subst i
    exact ha ⟨fun _ => hr,fun _ => hl⟩
  · exact fj.2 (hi j (ancestor wj rfl lt fun hd => over hd.symm))

def control (h : Answers F z) : Control f S :=
  ⟨F.schedule,F.nonempty,F.feasible,F.W,F.owner,joint F z,h.split⟩

theorem clear (i : Fin n) : Clear F i ↔ Clear h.control i := by
  have above (i j) : F.Above i j ↔ h.control.Above i j := Iff.rfl
  constructor
  · intro hi j hj
    have ha := (above _ _).mpr hj
    exact (h.boundary (fun k hk => hi k (F.trans hk ha))).high.mpr (hi j ha)
  · intro hi j hj
    by_cases hj' : Clear F j
    · exact (h.boundary hj').high.mp (hi j ((above _ _).mp hj))
    obtain ⟨k,hk,hkj⟩ := first_ancestor hj'
    exact False.elim (hk.2 ((h.boundary hk.1).high.mp
      (hi k ((above _ _).mp (F.trans hkj hj)))))

theorem stable : Stable h.control := by
  intro i hi
  have hc := (h.clear i).mpr hi.1
  have hf : First F i := ⟨hc,fun he => hi.2 ((h.boundary hc).high.mpr he)⟩
  have hl := h.protected_block hf
  exact ⟨fun he => hl.1 ((h.boundary hc).exit.symm.trans_lt he),
    fun he => hl.2 (((h.boundary hc).opposed x).exit.symm.trans_lt he)⟩

/-- Each final value either stays unchanged, is read directly from
one answer, or is one difference of an original value and one answer. -/
theorem bits {k l : ℕ} (hx : ∀ a, Bits (x a) k) (hφ : ∀ i a, Bits (F.lower i a) k)
    (hz : ∀ i ∈ queries F, ∀ j, Bits (z i j) l) (i : Fin n) (a : Arc V) :
    Bits (h.control.lower i a) (k+l+1) := by
  change Bits (joint F z (F.W i) a) _
  rcases h.origin _ a with eq|⟨j,hj,eq⟩
  · rw [eq]
    exact (hφ i a).mono (by omega)
  rw [eq]
  have hb := hz j (mem_filter.mp hj).1
  unfold changeTo reply
  split
  · exact (hb (arc a)).mono (by omega)
  · exact (hx a).sub (hb (arc a.swap))

end Answers
end ATSP.Runtime.Compact
