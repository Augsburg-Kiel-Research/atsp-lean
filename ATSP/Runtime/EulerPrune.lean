/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Normalize
public import ATSP.Machine.RuntimeMenu

/-! # Removing closed subwalks by a bounded right fold -/

@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Turing.MultiTapeTM Paths

variable {V A : Type} [DecidableEq V] [DecidableEq A]

def insertFirst (s : A) (l : List A) :=
  s :: (if s ∈ l then l.drop (l.idxOf s + 1) else l)

def clean : List A → List A
  | [] => []
  | s :: l => s :: prune s l

private theorem after (s : A) (l : List A) :
    (suffixAfter s l).getD l = if s ∈ l then l.drop (l.idxOf s + 1) else l := by
  induction l with
  | nil => simp [suffixAfter]
  | cons i l ih =>
    by_cases h : i = s
    · subst i
      simp [suffixAfter]
    by_cases hm : s ∈ l
    · have h' : suffixAfter s l ≠ none := fun h => suffixAfter_none h hm
      obtain ⟨m,he⟩ := Option.ne_none_iff_exists'.mp h'
      simp only [he,Option.getD_some,ite_eq_left hm] at ih
      simp [suffixAfter,h,hm,he,ih]
    · have hn : suffixAfter s l = none := by
        cases hh : suffixAfter s l with
        | none => rfl
        | some m =>
          obtain ⟨q,hq⟩ := suffixAfter_some hh
          exact (hm (by simp [hq])).elim
      simp [suffixAfter,h,hm,hn,Ne.symm h]

theorem clean_cons (s : A) (l : List A) :
    clean (s::l) = insertFirst s (clean l) := by
  cases l with
  | nil => simp [clean,insertFirst,prune]
  | cons i l => simp only [clean,insertFirst,prune,after]; rfl

theorem clean_sub (l : List A) : List.Sublist (clean l) l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons i l ih =>
    rw [clean_cons,insertFirst]
    apply List.Sublist.cons_cons
    split
    · exact (List.drop_sublist _ _).trans ih
    exact ih

theorem suffix_map (f : V ↪ A) (s : V) (l : List V) :
    suffixAfter (f s) (l.map f) = (suffixAfter s l).map (List.map f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,suffixAfter,f.injective.eq_iff]
    split <;> simp [ih]

theorem prune_map (f : V ↪ A) (s : V) (l : List V) :
    prune (f s) (l.map f) = (prune s l).map f := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,prune,prune,ih]
    dsimp only
    rw [← List.map_cons,suffix_map]
    cases suffixAfter s (i :: prune i l) <;> rfl

variable {Ω : Type*} {R : Type} [Code R] [Code A] {e : Ω → R}
    {s : Ω → A} {l : Ω → List A}

theorem insertFirst_time (hs : Runs e s) (hl : Runs e l) :
    Runs e (fun x => insertFirst (s x) (l x)) := by
  have i := (hl.pair hs).call (ComputableInPolyTime.idxOf code)
  exact hs.cons ((hl.member hs).branch (hl.drop (i.plus (.const 1))) hl)

theorem clean_time (hl : Runs e l) : Runs e (fun x => clean (l x)) := by
  have size := hl.count.times (((Runs.const 2).times hl.length).plus (.const 1))
  let step := fun (_ : Ω) (u : List A) => clean u.reverse
  have final : Runs e (fun x => step x (l x).reverse) := by
    refine hl.reverse.records.fold step (.const []) ?_ size.bound ?_
    · apply (insertFirst_time Runs.current Runs.before).congr
      intro t
      simp only [step,List.reverse_append,List.reverse_singleton,List.singleton_append,clean_cons]
    · intro x u hu
      have h := (clean_sub u.reverse).trans hu.sublist.reverse
      rw [List.reverse_reverse] at h
      exact bits_subset h.length_le h.subset
  simpa only [step,List.reverse_reverse] using final

theorem prune_time (hs : Runs e s) (hl : Runs e l) :
    Runs e (fun x => prune (s x) (l x)) :=
  (clean_time (hs.cons hl)).tail

end ATSP.Runtime.EulerPaths
