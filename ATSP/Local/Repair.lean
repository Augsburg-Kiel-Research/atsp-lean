/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Walks
public import ATSP.Network.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Repairing only noncentral shores

A shore containing the pivot is central. Tightness will imply that every
path of the flow already meets each central shore in a single interval.
The normalization below repairs the other shores while preserving upper
bounds on the number of entries into central and maximal noncentral sets.
-/

@[expose] public section
namespace ATSP.Local
open Finset Path Prices Network

variable {V : Type*} [DecidableEq V] {T R M : Finset V} {A : Finset (Finset V)}
    {s t v : V} {x : Amount V} {l : List V}

structure Shores (x : Amount V) (T : Finset V) (A : Finset (Finset V)) : Prop where
  inside : ∀ R ∈ A, R ⊆ T
  strong : ∀ R ∈ A, Strong x R
  laminar : ∀ R ∈ A, ∀ U ∈ A, Disjoint R U ∨ R ⊆ U ∨ U ⊆ R

def Outer (A : Finset (Finset V)) (M : Finset V) : Prop :=
  ∀ R ∈ A, Disjoint R M ∨ R ⊆ M

def remote (A : Finset (Finset V)) (v : V) := A.filter fun R => v ∉ R

theorem Shores.remote (h : Shores x T A) (v : V) : Shores x T (Local.remote A v) :=
  ⟨fun _ hi => h.inside _ (mem_filter.mp hi).1,
   fun _ hi => h.strong _ (mem_filter.mp hi).1,
   fun _ hi _ hj => h.laminar _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1⟩

theorem Shores.central (h : Shores x T A) (hm : M ∈ A) (hv : v ∈ M) :
    Outer (Local.remote A v) M := by
  intro R hr
  obtain ⟨hr,hn⟩ := mem_filter.mp hr
  rcases h.laminar R hr M hm with d|a|b
  · exact .inl d
  · exact .inr a
  · exact (hn (b hv)).elim

theorem Shores.maximal (h : Shores x T A) (hr : R ∈ A) :
    ∃ M ∈ A, R ⊆ M ∧ Outer A M := by
  let B := A.filter fun S => R ⊆ S
  obtain ⟨M,hm,hmax⟩ := exists_max_image B card ⟨R,mem_filter.mpr ⟨hr,Subset.rfl⟩⟩
  obtain ⟨hm,sub⟩ := mem_filter.mp hm
  refine ⟨M,hm,sub,fun U hu => ?_⟩
  rcases h.laminar U hu M hm with d|a|b
  · exact .inl d
  · exact .inr a
  · have eq := eq_of_subset_of_card_le b (hmax _ (mem_filter.mpr ⟨hu,Subset.trans sub b⟩))
    exact .inr eq.symm.subset

theorem repair (h : Shores x T A) (path : Route x T s t l) :
    ∃ q, Route x T s t q ∧ (s :: q).Nodup ∧ (∀ R ∈ A, Once R s q) ∧
      ∀ M, Outer A M → entries M s q ≤ entries M s l := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    swap
    · obtain ⟨q,hq,nd,hq'⟩ := path.prune
      exact ⟨q,hq,nd,fun R hr => (ne ⟨R,hr⟩).elim,fun M _ => hq' M⟩
    obtain ⟨R,hr,hmin⟩ := exists_min_image A card ne
    have mem {U} (hu : U ∈ A.erase R) := (mem_erase.mp hu).2
    have aux : Shores x T (A.erase R) :=
      ⟨fun _ hu => h.inside _ (mem hu), fun _ hu => h.strong _ (mem hu),
        fun _ hu _ hv => h.laminar _ (mem hu) _ (mem hv)⟩
    obtain ⟨q,hq,_,once,le⟩ := ih _ (erase_ssubset hr) aux
    obtain ⟨u,hu,ho,noMore⟩ := single_interval (h.strong _ hr) (h.inside _ hr) hq
    obtain ⟨w,hw,nd,hl⟩ := hu.prune
    refine ⟨w,hw,nd,fun U hU => ?_,fun M hm => ?_⟩
    · refine (hl _).trans ?_
      by_cases he : U = R
      · subst U
        exact ho
      refine (noMore U ?_).trans (once U (mem_erase.mpr ⟨he,hU⟩))
      rcases h.laminar _ hr _ hU with d|a|b
      · exact .inl d
      · exact .inr a
      · exact .inr (eq_of_subset_of_card_le b (hmin _ hU)).symm.subset
    · exact (hl M).trans ((noMore _ (hm R hr)).trans (le M fun _ hh => hm _ (mem hh)))

theorem hit_mono (sub : R ⊆ M) (s : V) (l : List V) : hit R s l ≤ hit M s l := by
  by_cases hd : Disjoint (s :: l).toFinset M
  · rw [hit,ite_eq_left (Disjoint.mono_right sub hd)]
    exact hit_nonneg _ _ _
  · exact (hit_le _ _ _).trans_eq (ite_eq_right hd).symm

omit [DecidableEq V] in
/-- Input and output lists can both be stored with the pivot last. -/
theorem reversed_strong (hs : Strong x R) : Strong (Rank.rev x) R := by
  intro i hi j hj
  have ht := hs j hj i hi
  clear hi hj
  induction ht with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨e.2.1,e.1,e.2.2⟩

omit [DecidableEq V] in
theorem Shores.reversed (h : Shores x T A) : Shores (Rank.rev x) T A :=
  ⟨h.inside,fun R hr => reversed_strong (h.strong R hr),h.laminar⟩

/-- Reversal preserves the indicator of every shore and the interval
property. It interchanges entries and exits. -/
theorem reverse_path (path : Route (Rank.rev x) T s t l) :
    ∃ m, Route x T t s m ∧ t :: m = (s :: l).reverse ∧
      ∀ R, entries R t m + (if t ∈ R then 1 else 0) =
        entries R s l + (if s ∈ R then 1 else 0) := by
  induction l generalizing s with
  | nil =>
    have e : s = t := path.walk.2
    subst t
    exact ⟨[],⟨⟨List.isChain_singleton _,rfl⟩,by simp [path.start]⟩,rfl,fun _ => rfl⟩
  | cons i l ih =>
    obtain ⟨m,hm,eq,hcnt⟩ := ih path.tail
    have he : Route x T i s [s] :=
      ⟨⟨List.isChain_cons_cons.mpr ⟨path.walk.1.rel,List.isChain_singleton _⟩,rfl⟩,
        by simp [path.start,path.tail.start]⟩
    refine ⟨m ++ [s],hm.append he,?_,fun R => ?_⟩
    · simp only [← List.cons_append,eq,List.reverse_cons]
    · rw [entries_append R hm,entries_cons R s i]
      have h := hcnt R
      by_cases hi : i ∈ R <;> by_cases hs : s ∈ R <;>
        simp only [entries_cons,show entries R s [] = 0 from rfl,enters,hi,hs,
          not_true_eq_false,not_false_eq_true,and_false,and_true,ite_true,ite_false] at h ⊢ <;>
        linarith

theorem reverse_valid (path : Route (Rank.rev x) T s t l) (nd : (s :: l).Nodup)
    (once : ∀ R ∈ A, Once R s l) :
    ∃ m, Route x T t s m ∧ (t :: m).Nodup ∧ (∀ R ∈ A, Once R t m) ∧
      ∀ R, hit R t m = hit R s l := by
  obtain ⟨m,hm,eq,hcnt⟩ := reverse_path path
  refine ⟨m,hm,by rw [eq,List.nodup_reverse]; exact nd,fun R hr => ?_,fun R => ?_⟩
  · have h := hcnt R
    have h' := once R hr
    by_cases ht : t ∈ R <;> by_cases hs : s ∈ R <;>
      simp only [Once,ht,hs,ite_true,ite_false] at h h' ⊢ <;> linarith
  · simp only [hit,eq,List.toFinset_reverse]

end ATSP.Local
