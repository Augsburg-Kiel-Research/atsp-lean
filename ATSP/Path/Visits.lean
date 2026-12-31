/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Packing
public import ATSP.Path.SupportWalk
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # Walks in a region and the number of visits to a shore -/

@[expose] public section
namespace ATSP.Path
open Finset Prices Network

variable {V : Type*} {s t u : V} {x : Amount V}
variable {S D : Finset V} {l m : List V}

structure Route (x : Amount V) (D : Finset V) (s t : V) (l : List V) : Prop where
  walk : SupportWalk x s t l
  stays : ∀ i ∈ s :: l, i ∈ D

theorem finish_last (s : V) (l : List V) : (s :: l).getLast? = some (finish s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact List.getLast?_cons_cons.trans (ih i)

theorem Route.last (h : Route x D s t l) : (s :: l).getLast? = some t :=
  (finish_last _ _).trans (congrArg some h.walk.2)

theorem Route.start (h : Route x D s t l) : s ∈ D := h.stays _ List.mem_cons_self

theorem Route.stop (h : Route x D s t l) : t ∈ D := h.stays _ (List.mem_of_getLast? h.last)

theorem Route.tail (h : Route x D s t (u :: l)) : Route x D u t l :=
  ⟨⟨h.walk.1.tail,h.walk.2⟩,fun i hi => h.stays i (List.mem_cons_of_mem _ hi)⟩

theorem Route.cons (h : Route x D u t l) (hs : s ∈ D) (he : 0 < x (s,u)) :
    Route x D s t (u :: l) :=
  ⟨⟨List.isChain_cons_cons.mpr ⟨he,h.walk.1⟩,h.walk.2⟩,List.forall_mem_cons.mpr ⟨hs,h.stays⟩⟩

theorem Route.append (h : Route x D s u l) (k : Route x D u t m) :
    Route x D s t (l ++ m) := by
  refine ⟨h.walk.append k.walk,?_⟩
  rw [← List.cons_append,List.forall_mem_append]
  exact ⟨h.stays,fun i hi => k.stays i (List.mem_cons_of_mem _ hi)⟩

theorem Route.split (h : Route x D s t (l ++ m)) :
    ∃ i, Route x D s i l ∧ Route x D i t m := by
  induction l generalizing s with
  | nil => exact ⟨s,⟨⟨List.isChain_singleton _,rfl⟩,by simp [h.start]⟩,h⟩
  | cons j l ih =>
    obtain ⟨i,hl,hm⟩ := ih h.tail
    exact ⟨i,hl.cons h.start h.walk.1.rel,hm⟩

theorem Route.mono (h : Route x S s t l) (hs : S ⊆ D) : Route x D s t l :=
  ⟨h.walk,fun i hi => hs (h.stays i hi)⟩

theorem route_of_reach (hs : s ∈ D) (hr : InSet x D s t) : ∃ l, Route x D s t l := by
  induction hr with
  | refl => exact ⟨[],⟨⟨List.isChain_singleton _,rfl⟩,by simp [hs]⟩⟩
  | @tail i j _ he ih =>
    obtain ⟨l,hl⟩ := ih
    have h : Route x D i j [j] :=
      ⟨⟨List.isChain_cons_cons.mpr ⟨he.2.2,List.isChain_singleton _⟩,rfl⟩,
        by simp [he.1,he.2.1]⟩
    exact ⟨_,hl.append h⟩

variable [DecidableEq V]

/-- Count entries after the starting position. A walk starting inside S
is allowed zero further entries when it visits S in a single interval. -/
def entries (S : Finset V) (s : V) (l : List V) :=
  charge (fun i j => enters S (i,j)) s l

def Once (S : Finset V) (s : V) (l : List V) : Prop :=
  entries S s l ≤ if s ∈ S then 0 else 1

theorem entries_nonneg (S : Finset V) (s : V) (l : List V) : 0 ≤ entries S s l :=
  charge_nonneg (fun _ _ => by unfold enters; split <;> simp) _ _

theorem entries_cons (S : Finset V) (s u : V) (l : List V) :
    entries S s (u :: l) = enters S (s,u) + entries S u l := rfl

theorem entries_append (S : Finset V) (h : Route x D s u l) (m : List V) :
    entries S s (l ++ m) = entries S s l + entries S u m :=
  h.walk.charge_append _ m

theorem entries_zero (h : Route x D s t l) (hS : Disjoint D S ∨ D ⊆ S) :
    entries S s l = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [entries_cons,ih h.tail,add_zero]
    rcases hS with hd|hd
    · simp [enters,disjoint_left.mp hd h.tail.start]
    · simp [enters,hd h.start]

theorem Route.prune (h : Route x D s t l) :
    ∃ m, Route x D s t m ∧ (s :: m).Nodup ∧ ∀ S, entries S s m ≤ entries S s l := by
  induction l generalizing s with
  | nil => exact ⟨[],h,List.nodup_singleton _,fun _ => le_rfl⟩
  | cons i l ih =>
    obtain ⟨m,hm,nd,hs⟩ := ih h.tail
    have le (S) : entries S s (i :: m) ≤ entries S s (i :: l) :=
      add_le_add_right (hs S) _
    have full := hm.cons h.start h.walk.1.rel
    by_cases hrep : s ∈ i :: m
    · obtain ⟨a,b,he⟩ := List.append_of_mem hrep
      have nd' : (s :: b).Nodup := by rw [he] at nd; exact nd.of_append_right
      have hf : Route x D s t ((a ++ [s]) ++ b) := by
        rw [← List.append_cons,← he]
        exact full
      obtain ⟨u,hu,hb⟩ := hf.split
      have eq : u = s := by
        have hlast := hu.last
        rw [← List.cons_append,List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        exact (Option.some.inj hlast).symm
      subst u
      refine ⟨b,hb,nd',fun S => le_trans ?_ (le S)⟩
      rw [he,List.append_cons,entries_append _ hu]
      exact le_add_of_nonneg_left (entries_nonneg _ _ _)
    · exact ⟨_,full,List.nodup_cons.mpr ⟨hrep,nd⟩,le⟩

end ATSP.Path
