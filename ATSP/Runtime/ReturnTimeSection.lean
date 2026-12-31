/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeProfile

/-! # Computing a component section by a single filter of the support path -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Prices Prices.Compact Finset

def visits {V : Type} [Fintype V] [DecidableEq V] {x : Amount V} {v : V} (a : Middle x v) :=
  a.start.val :: a.path

theorem section_eq {V : Type} [Fintype V] [DecidableEq V] (x : Amount V) (v t i : V)
    (l : List V) (h : SupportWalk x i t l) (meet : ∃ j ∈ i :: l, j ∈ component x v) :
    visits (Return.restrictPath x v t i l h meet).val =
      (i :: l).filter (fun j => decide (j ∈ Return.region x v)) := by
  induction l generalizing i with
  | nil =>
    have hi : i ∈ Return.region x v := by
      rw [Return.region_eq]
      simpa using meet
    rw [Return.restrictPath]
    simp [visits,Return.singleSection,hi]
  | cons j l ih =>
    rw [Return.restrictPath,List.filter_cons]
    split
    · next ht =>
      have hh : ∃ u ∈ j :: l, u ∈ component x v := by rwa [Return.region_eq] at ht
      have tail : SupportWalk x j t l := ⟨h.1.tail,h.2⟩
      have he := ih j tail hh
      dsimp only
      by_cases hi : i ∈ Return.region x v
      · rw [dite_eq_left hi]
        have hj : j ∈ component x v := by
          have hi' : i ∈ component x v := by rwa [Return.region_eq] at hi
          obtain ⟨u,hu,hu'⟩ := hh
          exact mem_component.mpr
            ⟨(tail.reaches_mem hu).trans (mem_component.mp hu').1,
              (mem_component.mp hi').2.tail h.1.rel⟩
        have hs := (Return.restrictPath x v t j l tail hh).property.start hj
        unfold visits at he
        rw [hs] at he
        rw [ite_eq_left (decide_eq_true hi),← he]
        rfl
      · rw [dite_eq_right hi,ite_eq_right (by simpa using hi)]
        exact he
    · next ht =>
      have hi : i ∈ Return.region x v := by
        rw [← Return.region_eq] at meet
        obtain ⟨a,ha,ha'⟩ := meet
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ha'
        · exact (ht ⟨a,ha,ha'⟩).elim
      have he : (j :: l).filter (fun k => decide (k ∈ Return.region x v)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨hm,hk⟩ := List.mem_filter.mp ha
        exact ht ⟨a,hm,of_decide_eq_true hk⟩
      rw [ite_eq_left (decide_eq_true hi),he]
      rfl

end ATSP.Runtime.ReturnTime
