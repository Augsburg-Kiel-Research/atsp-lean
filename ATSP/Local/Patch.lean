/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.History
public import ATSP.Network.Excursion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Applying Lemma 3 in either orientation

An opposite high exit is guaranteed at every nonempty subblock,
regardless of which images are deleted and which walk is selected.
Only internal labels are changed. This holds also for zero input
mass or zero diameter.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank Subtree

variable {V : Type*} [DecidableEq V] [Fintype V] {N T U : Finset V}
    {x φ ψ u : Amount V} {ρ : V → ℕ}

def opposite (x φ : Amount V) : Amount V := rev (x - φ)

omit [Fintype V] [DecidableEq V] in
theorem opposite_twice (x φ : Amount V) : opposite (rev x) (opposite x φ) = φ := by
  ext e
  simp [opposite,rev]

def Boundary (T : Finset V) (φ ψ : Amount V) : Prop :=
  ∀ a, ¬ (a.1 ∈ T ↔ a.2 ∈ T) → φ a = ψ a

omit [Fintype V] [DecidableEq V] in
theorem Boundary.opposed (h : Boundary T φ ψ) (x : Amount V) :
    Boundary T (opposite x φ) (opposite x ψ) := by
  intro a ha
  exact congrArg (fun r => x (a.2,a.1) - r) (h (a.2,a.1) fun e => ha e.symm)

theorem Boundary.exit (h : Boundary T φ ψ) : outgoing φ T = outgoing ψ T := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => h _ ?_
  exact fun eq => (mem_sdiff.mp hj).2 (eq.mp hi)

theorem Boundary.enter (h : Boundary T φ ψ) : incoming φ T = incoming ψ T := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => h _ ?_
  exact fun eq => (mem_sdiff.mp hj).2 (eq.mpr hi)

theorem Boundary.high (h : Boundary T φ ψ) : High x φ T ↔ High x ψ T := by
  change 1/2 ≤ outgoing φ T ∧ 1/2 ≤ outgoing (opposite x φ) T ↔ _
  rw [h.exit,(h.opposed x).exit]
  rfl

def Protected (T : Finset V) (x φ ψ : Amount V) : Prop :=
  (outgoing φ T < 1/2 → ∀ D : Subtree.Part T, 1/2 < outgoing (opposite x ψ) D.val) ∧
  (outgoing (opposite x φ) T < 1/2 → ∀ D : Subtree.Part T, 1/2 < outgoing ψ D.val)

theorem Protected.transfer (h : Protected T x φ ψ) (h' : ∀ a, ¬ inside U a → u a = ψ a)
    (hd : Disjoint T U) : Protected T x φ u := by
  have hb (D : Subtree.Part T) : Boundary D.val u ψ := by
    intro a ha
    apply h'
    rintro ⟨hl,hr⟩
    exact ha ⟨fun h => False.elim (disjoint_left.mp hd (D.property.2 h) hl),
      fun h => False.elim (disjoint_left.mp hd (D.property.2 h) hr)⟩
  exact ⟨fun he D => (h.1 he D).trans_eq ((hb D).opposed x).exit.symm,
    fun he D => (h.2 he D).trans_eq (hb D).exit.symm⟩

theorem patch (hx : TourFeasible x) (sp : Split ρ N x ψ) (ht : T.Nonempty)
    (hp : T ≠ univ) (sub : T ⊆ N) (rank : ∀ i ∈ T, ∀ j ∈ T, ρ i = ρ j)
    (hb : Boundary T ψ φ) :
    ∃ u, Split ρ N x u ∧ (∀ a, ¬ inside T a → u a = ψ a) ∧ Protected T x φ u := by
  have half := sp.half_exit hx sub ht hp
  change 1/2 ≤ outgoing ψ T ∨ 1/2 ≤ outgoing (opposite x ψ) T at half
  rw [hb.exit,(hb.opposed x).exit] at half
  by_cases lo : outgoing φ T < 1/2
  · obtain ⟨u,hfix,split,_,high⟩ := Subtree.low hx sp ht hp sub rank (hb.exit.trans_lt lo)
    exact ⟨u,split,hfix.same,fun _ => high,
      fun he => False.elim (he.not_ge (half.resolve_left lo.not_ge))⟩
  by_cases revlo : outgoing (opposite x φ) T < 1/2
  · obtain ⟨v,hfix,_,split,high⟩ := Subtree.low (rev_feasible hx) (sp.reversed hx)
      ht hp sub rank ((hb.opposed x).exit.trans_lt revlo)
    refine ⟨opposite (rev x) v,split,?_,fun he => False.elim (lo he),fun _ => high⟩
    intro a ha
    have eq := hfix.same (a.2,a.1) (fun h => ha ⟨h.2,h.1⟩)
    change rev x (a.2,a.1) - v (a.2,a.1) = _
    rw [eq]
    exact congrFun (opposite_twice x ψ) a
  exact ⟨ψ,sp,fun _ _ => rfl,fun he => False.elim (lo he),fun he => False.elim (revlo he)⟩

end ATSP.Local
