/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Twins
import Mathlib.GroupTheory.Perm.List

/-! # Encoding two paths as disjoint assignment cycles -/

@[expose] public section
namespace ATSP.Runtime.Twins

variable {U : Type} {R : U → U → Prop} {s t : U} {P : Fin 2 → List U}

def cycle (i : Fin 2) (p : List U) : List (Node U) := .inl i :: p.map Sum.inr

private theorem close (u : Node U) (i : Fin 2) (p : List U)
    (hc : (start s u :: (p ++ [t])).IsChain R)
    (h : ∀ a ∈ p, a ≠ s ∧ a ≠ t) :
    (u :: (p.map Sum.inr ++ [Sum.inl i])).IsChain (Allowed R s t) := by
  induction p generalizing u with
  | nil =>
    exact List.isChain_cons_cons.mpr ⟨Or.inr ⟨hc.rel,by simp⟩,List.isChain_singleton _⟩
  | cons a p ih =>
    refine List.isChain_cons_cons.mpr ⟨Or.inr ⟨hc.rel,?_⟩,ih (.inr a) hc.tail ?_⟩
    · rintro b hb
      obtain rfl := Sum.inr.inj hb
      exact h _ (List.mem_cons_self ..)
    · exact fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem next [DecidableEq U] {x : U} {l : List U} {a : U}
    (nd : (x :: l).Nodup) (chain : ((x :: l) ++ [x]).IsChain R)
    (ha : a ∈ x :: l) : R a ((x :: l).formPerm a) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
  have hc := List.isChain_iff_getElem.mp chain j (by simp; omega)
  rw [List.getElem_append_left hj] at hc
  by_cases hn : j+1 < (x :: l).length
  · rw [List.formPerm_apply_lt_getElem _ nd j hn]
    rwa [List.getElem_append_left hn] at hc
  · have eq : j = l.length := by simp at hj hn; omega
    subst j
    rw [List.formPerm_apply_getElem_length]
    rw [List.getElem_append_right (by simp)] at hc
    simpa using hc

variable [DecidableEq U]

private theorem Pair.permitted (h : Pair R s t P) (i : Fin 2) (a : Node U)
    (ha : a ∈ cycle i (P i)) : Allowed R s t a ((cycle i (P i)).formPerm a) := by
  have nd := h.nodup i
  have ht := List.nodup_append.mp nd.of_cons
  have ok : ∀ j ∈ P i, j ≠ s ∧ j ≠ t := by
    intro j hj
    exact ⟨fun eq => nd.notMem (List.mem_append_left _ (eq ▸ hj)),
      ht.2.2 j hj t (by simp)⟩
  have good : (cycle i (P i)).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp,ht.1.map (fun _ _ => Sum.inr.inj)⟩
  exact next good (close (.inl i) i (P i) (h.chain i) ok) ha

theorem Pair.permutation (h : Pair R s t P) :
    ∃ f : Node U → Node U, Function.Bijective f ∧ ∀ a, Allowed R s t a (f a) := by
  let l := cycle 0 (P 0)
  let r := cycle 1 (P 1)
  have dj : List.Disjoint l r := by
    intro a ha hb
    cases a with
    | inl i => simp [l,r,cycle] at ha hb; omega
    | inr i => exact h.sep (by simpa [l,cycle] using ha) (by simpa [r,cycle] using hb)
  refine ⟨r.formPerm ∘ l.formPerm,r.formPerm.bijective.comp l.formPerm.bijective,?_⟩
  intro a
  simp only [Function.comp_apply]
  by_cases h₀ : a ∈ l
  · rw [List.formPerm_apply_of_notMem (dj (l.formPerm_apply_mem_of_mem h₀))]
    exact h.permitted 0 a h₀
  rw [List.formPerm_apply_of_notMem h₀]
  by_cases h₁ : a ∈ r
  · exact h.permitted 1 a h₁
  rw [List.formPerm_apply_of_notMem h₁]
  cases a with
  | inr i => exact Or.inl ⟨i,rfl,rfl⟩
  | inl i =>
    have hne : i ≠ 0 ∧ i ≠ 1 := by simpa [l,r,cycle] using And.intro h₀ h₁
    omega

end ATSP.Runtime.Twins
