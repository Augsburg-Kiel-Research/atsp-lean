/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Rendering
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

/-! # Short support walks retaining all compulsory vertices

Split at a requested visit and partition the remaining requests between
the two pieces. Prune once between successive retained visits. Unlike a
metric shortcut, this stays on support arcs and inside the given zone.
-/

@[expose] public section
namespace ATSP.Runtime
open Finset ATSP.Path Network

variable {V : Type*} [DecidableEq V] [Fintype V] {x : Amount V} {D B : Finset V}
    {s t : V} {l : List V} {Y : Prices.Shore B → ℚ}

theorem shorten (R : Finset V) {s t : V} {l : List V} (h : Route x D s t l)
    (req : ∀ i ∈ R, i ∈ s :: l) :
    ∃ m, Route x D s t m ∧ (∀ i ∈ R, i ∈ s :: m) ∧
      (∀ S, entries S s m ≤ entries S s l) ∧ m.length ≤ (R.card+1)*Fintype.card V := by
  by_cases hn : R.Nonempty
  swap
  · obtain ⟨m,hm,nd,le⟩ := h.prune
    have hh := nd.length_le_card
    simp only [List.length_cons] at hh
    rw [not_nonempty_iff_eq_empty.mp hn] at *
    exact ⟨m,hm,by simp,le,by simpa using Nat.le_of_succ_le hh⟩
  obtain ⟨v,hv⟩ := hn
  have he := card_erase_add_one hv
  by_cases eq : v = s
  · obtain ⟨m,hm,visit,le,len⟩ := shorten (R.erase v) h
      (fun i hi => req i (mem_erase.mp hi).2)
    refine ⟨m,hm,fun i hi => ?_,le,len.trans (Nat.mul_le_mul_right _ (by omega))⟩
    by_cases h' : i = v
    · simp [h',eq]
    · exact visit i (mem_erase.mpr ⟨h',hi⟩)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem ((List.mem_cons.mp (req v hv)).resolve_left eq)
  have heq : a ++ v :: b = (a ++ [v]) ++ b := by simp
  rw [heq] at h req ⊢
  obtain ⟨u,hl,hr⟩ := h.split
  have huv : u = v := by
    have hh := hl.last
    rw [← List.cons_append] at hh
    rw [List.getLast?_append] at hh
    exact (Option.some.inj (show some v = some u from hh)).symm
  subst u
  let T := (s :: (a ++ [v])).toFinset
  have sum := card_inter_add_card_sdiff (R.erase v) T
  have visit (i) (hi : i ∈ (R.erase v) ∩ T) : i ∈ s :: (a ++ [v]) :=
    List.mem_toFinset.mp (mem_inter.mp hi).2
  have rest (i) (hi : i ∈ (R.erase v) \ T) : i ∈ v :: b := by
    have hn' := (mem_sdiff.mp hi).2
    have hh := req i (mem_erase.mp (mem_sdiff.mp hi).1).2
    rw [← List.cons_append,List.mem_append] at hh
    exact List.mem_cons_of_mem _ (hh.resolve_left (fun h => hn' (List.mem_toFinset.mpr h)))
  obtain ⟨p,hp,vp,lp,sp⟩ := shorten ((R.erase v) ∩ T) hl visit
  obtain ⟨q,hq,vq,lq,sq⟩ := shorten ((R.erase v) \ T) hr rest
  refine ⟨p ++ q,hp.append hq,fun i hi => ?_,fun S => ?_,?_⟩
  · rw [← List.cons_append,List.mem_append]
    have endpt : v ∈ s :: p := List.mem_of_getLast? hp.last
    by_cases h' : i = v
    · exact .inl (h'.symm ▸ endpt)
    have hm := mem_erase.mpr ⟨h',hi⟩
    by_cases ht : i ∈ T
    · exact .inl (vp _ (mem_inter.mpr ⟨hm,ht⟩))
    exact .inr ((List.mem_cons.mp (vq _ (mem_sdiff.mpr ⟨hm,ht⟩))).resolve_left h')
  · rw [entries_append S hp,entries_append S hl]
    exact add_le_add (lp _) (lq _)
  · rw [List.length_append]
    refine (Nat.add_le_add sp sq).trans_eq ?_
    rw [← Nat.add_mul]
    exact congrArg (· * Fintype.card V) (by omega)
termination_by R.card
decreasing_by all_goals first | omega | (unfold T at sum; omega)

theorem short_toll (hn : ∀ S, 0 ≤ Y S) (h : Route x D s t l) :
    ∃ m, Route x D s t m ∧ (s :: l).toFinset ⊆ (s :: m).toFinset ∧
      charge (toll Y) s m ≤ charge (toll Y) s l ∧
      m.length ≤ (Fintype.card V + 1) * Fintype.card V := by
  obtain ⟨m,hm,v,le,len⟩ := shorten (s :: l).toFinset h (fun _ hi => List.mem_toFinset.mp hi)
  refine ⟨m,hm,fun i hi => List.mem_toFinset.mpr (v i hi),?_,
    len.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_univ _) _))⟩
  have hh := sum_le_sum (s := univ) (fun S _ => mul_le_mul_of_nonneg_left (le S.val) (hn S))
  rw [← toll_entries Y hm.walk,← toll_entries Y h.walk] at hh
  linarith only [hh]

end ATSP.Runtime
