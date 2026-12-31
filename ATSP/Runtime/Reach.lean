/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Blocks
import Mathlib.Logic.Relation

/-! # Computing a strong component by two finite searches

The next round uses only the materialized vertex set from the preceding
round. Each round tests at most n² ordered pairs. There is no search
over subsets or over walks.
-/

@[expose] public section
namespace ATSP.Runtime.Reach
open Finset Relation
variable {V : Type*} [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r]

def step (T : Finset V) := T ∪ univ.filter (fun v => ∃ u ∈ T, r u v)

def run (s : V) : ℕ → Finset V
  | 0 => {s}
  | k+1 => step r (run s k)

def search (s : V) := run r s (Fintype.card V)

theorem subset (T : Finset V) : T ⊆ step r T := subset_union_left

theorem progress (s : V) (k : ℕ) :
    step r (run r s k) = run r s k ∨ k+1 ≤ (run r s k).card := by
  induction k with
  | zero => right; simp [run]
  | succ k ih =>
    rw [run]
    rcases ih with hs|hc
    · left; rw [hs,hs]
    · by_cases eq : step r (run r s k) = run r s k
      · left; rw [eq,eq]
      exact Or.inr (Nat.succ_le_of_lt (hc.trans_lt (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset r _,Ne.symm eq⟩))))

theorem fixed (s : V) : step r (search r s) = search r s :=
  (progress r s (Fintype.card V)).resolve_right fun h =>
    Nat.not_succ_le_self _ (h.trans (card_le_univ _))

theorem mem (s v : V) : v ∈ search r s ↔ ReflTransGen r s v := by
  constructor
  · have aux (k : ℕ) (u : V) (hu : u ∈ run r s k) : ReflTransGen r s u := by
      induction k generalizing u with
      | zero =>
        rw [run,mem_singleton] at hu
        rw [hu]
      | succ k ih =>
        rw [run] at hu
        rcases mem_union.mp hu with h|h
        · exact ih _ h
        obtain ⟨i,hi,he⟩ := (mem_filter.mp h).2
        exact (ih i hi).tail he
    exact aux _ _
  · intro h
    induction h with
    | refl =>
      unfold search
      generalize Fintype.card V = n
      induction n with
      | zero => simp [run]
      | succ n ih => exact subset r _ ih
    | @tail a b _ he ih =>
      rw [← fixed r s]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,ih,he⟩)

def component (s : V) := search r s ∩ search (fun i j => r j i) s

theorem component_iff (s v : V) :
    v ∈ component r s ↔ ReflTransGen r s v ∧ ReflTransGen r v s := by
  rw [component,mem_inter,mem,mem]
  exact and_congr_right fun _ => reflTransGen_swap

variable {x : Amount V} {T : Finset V} {s : V}

abbrev adj (x : Amount V) (T : Finset V) (u v : V) :=
  u ∈ T ∧ v ∈ T ∧ 0 < x (u,v)

def scc (x : Amount V) (T : Finset V) (s : V) := component (adj x T) s

theorem scc_mem : s ∈ scc x T s := (component_iff _ _ _).mpr ⟨.refl,.refl⟩

theorem inside (h : s ∈ T) : scc x T s ⊆ T := by
  intro v hv
  rcases ((component_iff _ _ _).mp hv).1 with _|⟨_,he⟩
  · exact h
  · exact he.2.1

theorem restrict {u v : V} (hu : ReflTransGen (adj x T) s u)
    (h : ReflTransGen (adj x T) u v) (hv : ReflTransGen (adj x T) v s) :
    ReflTransGen (adj x (scc x T s)) u v := by
  induction h with
  | refl => exact .refl
  | @tail a b ha he ih =>
    have back := (ReflTransGen.single he).trans hv
    exact (ih back).tail ⟨(component_iff _ _ _).mpr ⟨hu.trans ha,back⟩,
      (component_iff _ _ _).mpr ⟨(hu.trans ha).tail he,hv⟩,he.2.2⟩

theorem strong : Prices.Strong x (scc x T s) := by
  intro u hu v hv
  obtain ⟨a,b⟩ := (component_iff _ _ _).mp hu
  obtain ⟨c,d⟩ := (component_iff _ _ _).mp hv
  exact restrict a (b.trans c) d

theorem max {U : Finset V} (h : Prices.Strong x U) (hu : U ⊆ T) (hs : s ∈ U) :
    U ⊆ scc x T s := fun _ hv =>
  (component_iff _ _ _).mpr ⟨Deletion.grow h hs hv hu,Deletion.grow h hv hs hu⟩

end ATSP.Runtime.Reach
