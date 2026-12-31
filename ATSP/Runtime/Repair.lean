/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Normalize
public import ATSP.Local.Lists
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Preserving the entering-cut bound in the repair pass

Only shores missing the pivot are repaired. Each central shore is
outer to this family. Pruning can only lower its entry count.
-/

@[expose] public section
namespace ATSP.Runtime.Paths
open Finset ATSP.Path Network Prices Local

variable {V : Type} [DecidableEq V] [Fintype V] {T : Finset V} {s t v : V}
    {x f : Amount V} {L l : List V} {A : List (Finset V)} {p : Piece V}

theorem sweep_outer (full : ∀ i, i ∈ L)
    (lam : ∀ S ∈ A, ∀ U ∈ A, Disjoint S U ∨ S ⊆ U ∨ U ⊆ S)
    (strong : ∀ S ∈ A, Strong x S)
    (sub : ∀ S ∈ A, S ⊆ T)
    (sorted : A.Pairwise (fun S U => S.card ≤ U.card)) (h : Route x T s t l)
    (M : Finset V) (out : ∀ R ∈ A, Disjoint R M ∨ R ⊆ M) :
    entries M s (sweep L x T s l A) ≤ entries M s l := by
  induction A with
  | nil => exact le_rfl
  | cons S A ih =>
    have mem {U} (hU : U ∈ A) := List.mem_cons_of_mem S hU
    have sort := (List.pairwise_cons.mp sorted).2
    have lam' := fun U hu R hr => lam U (mem hu) R (mem hr)
    have strong' := fun U hu => strong U (mem hu)
    have sub' := fun U hu => sub U (mem hu)
    have hm := (sweep_spec full lam' strong'
      (fun U hu => Or.inr (Or.inl (sub' U hu))) sort h).1
    have hs := sub S List.mem_cons_self
    have le := (single_interval_spec full (strong S List.mem_cons_self) hs hm).2.2.2
    rw [sweep]
    dsimp only
    rw [ite_eq_left hs]
    exact (le M (out S List.mem_cons_self)).trans
      (ih lam' strong' sub' sort fun R hr => out R (mem hr))

theorem repair_spec (full : ∀ i, i ∈ L) (hs : Shores x T A.toFinset) (h : Route x T s t l) :
    let q := normalize L x T A s l
    Route x T s t q ∧ (s :: q).Nodup ∧ (∀ R ∈ A.toFinset, Once R s q) ∧
      ∀ M, Outer A.toFinset M → entries M s q ≤ entries M s l := by
  have mem {R} (hr : R ∈ A) := List.mem_toFinset.mpr hr
  have ord {R} (hr : R ∈ orderShores A) := mem (List.mem_mergeSort.mp hr)
  obtain ⟨hl,hn,_,ho⟩ := normalize_spec (A := A) full
    (fun U hu R hr => hs.laminar U (mem hu) R (mem hr))
    (fun U hu => hs.strong U (mem hu))
    (fun U hu => Or.inr (Or.inl (hs.inside U (mem hu)))) h
  refine ⟨hl,hn,fun S hS => ho S (List.mem_toFinset.mp hS),fun M hm => ?_⟩
  have lam := fun U hu R hr => hs.laminar U (ord hu) R (ord hr)
  have st := fun U hu => hs.strong U (ord hu)
  have sub := fun U hu => hs.inside U (ord hu)
  have he := (sweep_spec full lam st (fun U hu => Or.inr (Or.inl (sub U hu)))
    (sorted_shores A) h).1
  exact ((prune_spec he).2.2 M).trans
    (sweep_outer full lam st sub (sorted_shores A) h M fun R hr => hm R (ord hr))

def remotes (A : List (Finset V)) (v : V) := A.filter fun R => decide (v ∉ R)

def fix (L : List V) (x : Amount V) (T : Finset V) (v : V) (A : List (Finset V))
    (p : Piece V) : Piece V :=
  ⟨p.outside,p.start,normalize L x T (remotes A v) p.start p.tail⟩

theorem fix_spec (full : ∀ i, i ∈ L) (h : Supply x f T v) (hs : Shores x T A.toFinset)
    (ht : ∀ R ∈ A.toFinset, incoming x R = 1) (hp : Inward f T v p) :
    let q := fix L x T v A p
    Inward x T v q ∧ (q.start :: q.tail).Nodup ∧ q.label = p.label ∧
      (∀ R ∈ A.toFinset, Once R q.start q.tail) ∧
      ∀ M ∈ remote A.toFinset v, Outer (remote A.toFinset v) M →
        q.indicator M ≤ incoming p.arcs M := by
  have eq : (remotes A v).toFinset = remote A.toFinset v := by
    ext R; simp [remotes,remote]
  have hr := repair_spec (A := remotes A v) full (eq.symm ▸ hs.remote v) (hp.mono h.le).inside
  rw [eq] at hr
  obtain ⟨hl,nd,once,le⟩ := hr
  let l := normalize L x T (remotes A v) p.start p.tail
  refine ⟨⟨hp.exterior,(hp.mono h.le).port,hl⟩,nd,rfl,?_,?_⟩
  · intro R hr
    by_cases hv : v ∈ R
    · have h₀ := once_of_closed hp.inside (R := R)
        (fun _ _ => h.closed (hs.inside _ hr) hv (ht _ hr))
      exact (le R (hs.central hr hv)).trans h₀
    exact once _ (mem_filter.mpr ⟨hr,hv⟩)
  · intro M hm ho
    have sub := hs.inside M (mem_filter.mp hm).1
    have out : p.outside ∉ M := fun he => hp.exterior (sub he)
    rw [Piece.incoming]
    change hit M p.start l ≤ enters M (p.outside,p.start) + _
    rw [hit_eq (once _ hm)]
    simp only [enters,out,not_false_eq_true,and_true]
    exact add_le_add_right (le _ ho) _

end ATSP.Runtime.Paths
