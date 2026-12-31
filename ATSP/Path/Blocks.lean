/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Avoid
public import ATSP.Path.Components
import Mathlib.Data.Finset.Max

/-! # Contract maximal positive shores for the two-path argument -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [DecidableEq V] {s t : V} {x : Amount V}
variable {Y : Shore {s,t} → ℚ}

abbrev Block (V : Type*) := Finset V × Bool

/-- Each positive shore is part of one common block. Unpriced internal
vertices have two copies. -/
structure Blocks (s t : V) (x : Amount V) (Y : Shore {s,t} → ℚ) (tag : V → Bool → Block V) :
    Prop where
  source : ∀ b, tag s b = ({s},true)
  sink : ∀ b, tag t b = ({t},true)
  mem : ∀ i b, i ∈ (tag i b).1
  strong : ∀ i b, Strong x (tag i b).1
  rigid : ∀ i b, i ≠ s → i ≠ t → (tag i b).2 ≠ b →
    ∃ S, 0 < Y S ∧ (tag i b).1 = S.val
  paid : ∀ i b, ∀ S, 0 < Y S → (∃ j ∈ (tag i b).1, j ∈ S.val) →
    (tag i b).2 = true ∧ S.val ⊆ (tag i b).1 ∧ ∃ T, 0 < Y T ∧ (tag i b).1 = T.val

variable {tag : V → Bool → Block V}

/-- Two blocks meeting the same positive shore coincide. -/
theorem Blocks.agree (H : Blocks s t x Y tag) {i j : V} {b c : Bool}
    {S : Shore {s,t}} (hS : 0 < Y S)
    (hi : ∃ k ∈ (tag i b).1, k ∈ S.val) (hj : ∃ k ∈ (tag j c).1, k ∈ S.val) :
    tag i b = tag j c := by
  obtain ⟨hb,h₁,T,ht,et⟩ := H.paid i b S hS hi
  obtain ⟨hc,h₂,U,hu,eu⟩ := H.paid j c S hS hj
  obtain ⟨k,hk⟩ := S.property.1
  have one := (H.paid i b U hu ⟨k,h₁ hk,eu ▸ h₂ hk⟩).2.1
  have two := (H.paid j c T ht ⟨k,h₂ hk,et ▸ h₁ hk⟩).2.1
  rw [← eu] at one
  rw [← et] at two
  exact Prod.ext (Subset.antisymm two one) (hb.trans hc.symm)

variable [Fintype V]

theorem blocks {π : V → ℚ} {c : Amount V} (H : System (terminals s t) c x Y π) :
    ∃ tag, Blocks s t x Y tag := by
  classical
  have ex (i : V) : ∃ B : Finset V, i ∈ B ∧
      (∀ S, 0 < Y S → i ∈ S.val → S.val ⊆ B) ∧
      ((B = {i} ∧ ∀ S, 0 < Y S → i ∉ S.val) ∨ ∃ S, 0 < Y S ∧ B = S.val) := by
    let A := univ.filter fun S => 0 < Y S ∧ i ∈ S.val
    by_cases h : A.Nonempty
    · obtain ⟨B,hb,hmax⟩ := exists_max_image A (fun S => S.val.card) h
      obtain ⟨hp,hi⟩ := (mem_filter.mp hb).2
      refine ⟨B.val,hi,fun S hs hsi => ?_,Or.inr ⟨B,hp,rfl⟩⟩
      rcases H.laminar S B hs hp with hd|hsub|hsub
      · exact (disjoint_left.mp hd hsi hi).elim
      · exact hsub
      have hh := hmax S (mem_filter.mpr ⟨mem_univ _,hs,hsi⟩)
      exact (eq_of_subset_of_card_le hsub hh).symm.subset
    · have h₀ (S) (hs : 0 < Y S) : i ∉ S.val :=
        fun hi => h ⟨S,mem_filter.mpr ⟨mem_univ _,hs,hi⟩⟩
      exact ⟨{i},mem_singleton_self _,fun S hs hi => (h₀ S hs hi).elim,Or.inl ⟨rfl,h₀⟩⟩
  choose B hm sub desc using ex
  have avoid {u : V} (hu : u ∈ ({s,t} : Finset V)) : B u = {u} := by
    rcases desc u with h|⟨S,_,he⟩
    · exact h.1
    exact (disjoint_left.mp S.property.2 (he ▸ hm u) hu).elim
  let tag (i : V) (b : Bool) : Block V :=
    (B i,if i = s ∨ i = t ∨ (∃ S, 0 < Y S ∧ B i = S.val) then true else b)
  refine ⟨tag,fun b => ?_,fun b => ?_,fun i _ => hm i,fun i _ => ?_,?_,?_⟩
  · simp [tag,avoid (u := s) (by simp)]
  · simp [tag,avoid (u := t) (by simp)]
  · change Strong x (B i)
    rcases desc i with ⟨e,_⟩|⟨S,hs,e⟩
    · rw [e]
      intro u hu v hv
      have h := (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
      subst v
      exact .refl
    · rw [e]
      exact H.strong _ hs
  · intro i b hs ht h
    by_contra hn
    change ¬∃ S, 0 < Y S ∧ B i = S.val at hn
    simp only [tag,hs,ht,hn,or_self,ite_false,ne_eq,not_true_eq_false] at h
  · rintro i b S hs ⟨j,hj,hjs⟩
    change j ∈ B i at hj
    have hh : i ∈ S.val ∨ S.val ⊆ B i := by
      rcases desc i with ⟨e,h⟩|⟨T,ht,e⟩
      · rw [e,mem_singleton] at hj
        exact Or.inl (hj ▸ hjs)
      · rw [e] at hj ⊢
        rcases H.laminar S T hs ht with hd|hsub|hsub
        · exact (disjoint_left.mp hd hjs hj).elim
        · exact Or.inr hsub
        · exact Or.inl (hsub (e ▸ hm i))
    have cover : S.val ⊆ B i := hh.elim (sub i S hs) id
    have hb : ∃ T, 0 < Y T ∧ B i = T.val := by
      rcases desc i with ⟨e,h⟩|h
      · rw [e,mem_singleton] at hj
        exact (h S hs (hj ▸ hjs)).elim
      · exact h
    exact ⟨ite_eq_left (Or.inr (Or.inr hb)),cover,hb⟩

end ATSP.Path
