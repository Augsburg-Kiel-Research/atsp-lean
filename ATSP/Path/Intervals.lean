/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Visits
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Visiting a laminar family of strong shores in single intervals

Repair a smaller shore after all its proper ancestors. From the first
to the last visit, replace the walk by an internal walk. This operation
cannot increase the entry counts of ancestors or of disjoint shores.
The last step removes all repetitions without increasing any count.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Network

variable {V : Type*} [DecidableEq V] {s t : V} {x : Amount V}
variable {S D : Finset V} {l : List V}

private theorem to_inside (hs : Strong x S) (sub : S ⊆ D)
    (h : Route x D s t l) (ht : t ∈ S) :
    ∃ m, Route x D s t m ∧ Once S s m ∧
      ∀ T, Disjoint S T ∨ S ⊆ T → entries T s m ≤ entries T s l := by
  induction l generalizing s with
  | nil => exact ⟨[],h,by unfold Once entries; rw [Network.charge]; split <;> simp,fun _ _ => le_rfl⟩
  | cons i l ih =>
    by_cases h₀ : s ∈ S
    · obtain ⟨m,hm⟩ := route_of_reach h₀ (hs s h₀ t ht)
      refine ⟨m,hm.mono sub,?_,fun T hT => ?_⟩
      · rw [Once,entries_zero hm (Or.inr Subset.rfl),ite_eq_left h₀]
      · rw [entries_zero hm hT]
        exact entries_nonneg _ _ _
    · obtain ⟨m,hm,ho,hT⟩ := ih h.tail
      refine ⟨i :: m,hm.cons h.start h.walk.1.rel,?_,fun T hh => add_le_add_right (hT T hh) _⟩
      unfold Once at ho ⊢
      rw [entries_cons]
      by_cases hi : i ∈ S <;> simp [enters,h₀,hi] at ho ⊢ <;> linarith

theorem single_interval (hs : Strong x S) (sub : S ⊆ D) (h : Route x D s t l) :
    ∃ m, Route x D s t m ∧ Once S s m ∧
      ∀ T, Disjoint S T ∨ S ⊆ T → entries T s m ≤ entries T s l := by
  induction l using List.reverseRecOn generalizing t with
  | nil => exact ⟨[],h,by unfold Once entries; rw [Network.charge]; split <;> simp,fun _ _ => le_rfl⟩
  | append_singleton l i ih =>
    by_cases ht : t ∈ S
    · exact to_inside hs sub h ht
    obtain ⟨j,hj,hij⟩ := h.split
    obtain ⟨m,hm,ho,hT⟩ := ih hj
    have e : i = t := hij.walk.2
    subst i
    refine ⟨_,hm.append hij,?_,fun T hh => ?_⟩
    · rw [Once,entries_append _ hm]
      have he : entries S j [t] = 0 := by simp [entries,Network.charge,enters,ht]
      rw [he,add_zero]
      exact ho
    · rw [entries_append _ hm,entries_append _ hj]
      exact add_le_add_left (hT T hh) _

/-- Single-interval normalization inside a prescribed region D. The index
type and family are arbitrary, so the lemma also applies to support tables
for the tour problem. -/
theorem normalize {I : Type*} (A : Finset I) (shore : I → Finset V)
    (lam : ∀ i ∈ A, ∀ j ∈ A, Disjoint (shore i) (shore j) ∨
      shore i ⊆ shore j ∨ shore j ⊆ shore i)
    (strong : ∀ i ∈ A, Strong x (shore i))
    (allowed : ∀ i ∈ A, Disjoint D (shore i) ∨ shore i ⊆ D)
    (h : Route x D s t l) :
    ∃ m, Route x D s t m ∧ (s :: m).Nodup ∧ ∀ i ∈ A, Once (shore i) s m := by
  classical
  suffices exists_m : ∃ m, Route x D s t m ∧ ∀ i ∈ A, Once (shore i) s m by
    obtain ⟨m,hm,ho⟩ := exists_m
    obtain ⟨p,hp,nd,hle⟩ := hm.prune
    exact ⟨p,hp,nd,fun i hi => (hle _).trans (ho i hi)⟩
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ne : A.Nonempty
    swap
    · exact ⟨l,h,fun i hi => (ne ⟨i,hi⟩).elim⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image A (fun j => (shore j).card) ne
    have mem {j} (hj : j ∈ A.erase i) := (mem_erase.mp hj).2
    obtain ⟨m,hm,ho⟩ := ih _ (erase_ssubset hi)
      (fun j hj k hk => lam j (mem hj) k (mem hk))
      (fun j hj => strong j (mem hj)) (fun j hj => allowed j (mem hj))
    rcases allowed i hi with hd|hd
    · refine ⟨m,hm,fun j hj => ?_⟩
      by_cases he : j = i
      · subst j
        rw [Once,entries_zero hm (Or.inl hd)]
        split <;> simp
      · exact ho _ (mem_erase.mpr ⟨he,hj⟩)
    obtain ⟨p,hp,once,noMore⟩ := single_interval (strong i hi) hd hm
    refine ⟨p,hp,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j
      exact once
    refine (noMore _ ?_).trans (ho _ (mem_erase.mpr ⟨he,hj⟩))
    rcases lam i hi j hj with h₁|h₂|h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact Or.inr (eq_of_subset_of_card_le h₃ (hmin j hj)).symm.subset

end ATSP.Path
