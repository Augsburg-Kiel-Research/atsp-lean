/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Match
public import ATSP.Path.Trials
public import ATSP.Path.Table
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Backward selection along the support chain

The value prescribed at the last component is independent of the first.
Every other choice depends only on its successor, whose predecessor set
is strictly larger. This makes the simultaneous local equations solvable.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

theorem backward_choice {I : Type*} [Fintype I] (A : I → Type*) (ne : ∀ i, Nonempty (A i))
    (next : I → I) (rank : I → ℕ) (r : ∀ i, A i → A (next i) → Prop)
    (last : ∀ i, rank (next i) ≤ rank i → ∃ a, ∀ b, r i a b)
    (step : ∀ i b, ∃ a, r i a b) :
    ∃ a : ∀ i, A i, ∀ i, r i (a i) (a (next i)) := by
  classical
  suffices hh : ∀ S : Finset I, ∃ a : ∀ i, A i, ∀ i ∈ S,
      ∀ b, (rank i < rank (next i) → b = a (next i)) → r i (a i) b by
    obtain ⟨a,ha⟩ := hh univ
    exact ⟨a,fun i => ha i (mem_univ _) _ (fun _ => rfl)⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    swap
    · exact ⟨fun i => Classical.choice (ne i),fun i hi => (h ⟨i,hi⟩).elim⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image S rank h
    obtain ⟨a,ha⟩ := ih _ (erase_ssubset hi)
    have one : ∃ v, ∀ b, (rank i < rank (next i) → b = a (next i)) → r i v b := by
      rcases lt_or_ge (rank i) (rank (next i)) with ht|ht
      · obtain ⟨v,hv⟩ := step i (a (next i))
        exact ⟨v,fun _ hb => (hb ht).symm ▸ hv⟩
      obtain ⟨v,hv⟩ := last i ht
      exact ⟨v,fun b _ => hv b⟩
    obtain ⟨v,hv⟩ := one
    refine ⟨Function.update a i v,fun j hj b hb => ?_⟩
    have same (h : rank j < rank (next j)) : b = a (next j) := by
      have hn : next j ≠ i := fun e => h.not_ge (e.symm ▸ hmin j hj)
      exact (hb h).trans (Function.update_of_ne hn _ _)
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      exact hv b same
    rw [Function.update_of_ne he]
    exact ha j (mem_erase.mpr ⟨he,hj⟩) b same

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {v w : V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

omit [DecidableEq V] in
theorem Step.strict (h : Step x s t v w) (ht : t ∉ component x v) :
    (older x v).card < (older x w).card := by
  rcases h with ⟨h,_⟩|⟨i,j,hi,hj,hj',he⟩
  · exact (ht h).elim
  have hn : i ∉ component x w := by
    intro h'
    rw [← component_eq hi,component_eq h'] at hj'
    exact hj' hj
  have ho := enter_older he hj hn
  have h₁ : v ∈ older x w :=
    mem_older.mpr ⟨(mem_component.mp hi).2.trans (mem_older.mp ho).1,
      fun h => (mem_older.mp ho).2 (h.trans (mem_component.mp hi).2)⟩
  refine card_lt_card ⟨fun k hk => ?_,fun h => component_ne_older (self_component x v) (h h₁)⟩
  exact mem_older.mpr ⟨(mem_older.mp hk).1.trans (mem_older.mp h₁).1,
    fun h => (mem_older.mp hk).2 ((mem_older.mp h₁).1.trans h)⟩

structure Chain (hx : PathFeasible s t x) (R : Finset V) where
  next : Equiv.Perm R
  step : ∀ v, Step x s t v.val (next v).val
  pair : ∀ v, Exits hx v.val ≃ Entrances hx (next v).val
  matched : ∀ v a, Match a (pair v a)

theorem chain_exists (hr : Representatives x R) (hx : PathFeasible s t x) :
    Nonempty (Chain hx R) := by
  obtain ⟨f,hf⟩ := next_perm hr hx
  choose p hp using fun v => (hf v).pairing hx hr v (f v)
  exact ⟨f,hf,p,hp⟩

variable (C : Chain hx R) (d : Metrics x) (Y : Shore {s,t} → ℚ) (K : ℚ) (G : V → ℚ)

noncomputable def Chain.context (v : R) (u : component x (C.next v).val) (a : Exits hx v.val) :=
  if t ∈ component x v.val then 0
  else (d (C.next v).val).cost u (C.pair v a).val.1 - G (C.next v).val

abbrev LocalTrials (hx : PathFeasible s t x) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (G : V → ℚ) (v : V) (l : Exits hx v → ℚ) :=
  Trials (exitPorts hx v).trim (d v) l (fun i => halfPrice Y i.val) K (G v)

structure Backward (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (G : V → ℚ) where
  l : ∀ v : R, Exits hx v.val → ℚ
  trials : ∀ v, LocalTrials hx Y d K G v.val (l v)
  fixed : ∀ v, l v = C.context d G v (trials (C.next v)).stop

theorem backward_exists (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (K : ℚ) (G : V → ℚ) : Nonempty (Backward C Y d K G) := by
  let A (v : R) := Σ l : Exits hx v.val → ℚ, LocalTrials hx Y d K G v.val l
  have tr (v : R) (l : Exits hx v.val → ℚ) : Nonempty (LocalTrials hx Y d K G v.val l) :=
    trials_exist _ _ _ _ _ _
  have ne (v : R) : Nonempty (A v) := ⟨0,Classical.choice (tr v 0)⟩
  let r (v : R) (a : A v) (b : A (C.next v)) := a.1 = C.context d G v b.2.stop
  have last (v : R) (h : (older x (C.next v).val).card ≤ (older x v.val).card) :
      ∃ a : A v, ∀ b, r v a b := by
    have ht : t ∈ component x v.val := by_contra fun hn => ((C.step v).strict hn).not_ge h
    refine ⟨⟨0,Classical.choice (tr v 0)⟩,fun b => ?_⟩
    unfold r
    funext j
    simp [Chain.context,ht]
  have step (v : R) (b : A (C.next v)) : ∃ a, r v a b :=
    ⟨⟨_,Classical.choice (tr v (C.context d G v b.2.stop))⟩,rfl⟩
  obtain ⟨a,ha⟩ := backward_choice A ne C.next (fun v => (older x v.val).card) r last step
  exact ⟨fun v => (a v).1,fun v => (a v).2,ha⟩

end ATSP.Path
