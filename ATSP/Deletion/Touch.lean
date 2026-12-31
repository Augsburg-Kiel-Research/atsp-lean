/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.TraceEnds
import Mathlib.Tactic.Linarith

/-! # The two possible incidents of a gate -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)

theorem hcut {a : s.A} {g g' : Gate n}
    (ht : 0 < a.2.val) (hu : a.2.val ≤ x a.1) (ha : s.head a i = some (g,g')) :
    (a.1.2 ∈ (f i).zone ∧ a.1.1 ∉ (f i).zone) ∧
    ((g = (i,1) ∧ g' = (i,2) ∧ a.2.val ≤ (s.p i).takeIn a.1) ∨
     (g = (i,0) ∧ g' = (i,0) ∧ x a.1 - (s.p i).enter a.1 < a.2.val)) := by
  have act := Bands.used ((s.p i).headBand i a.1) ht hu ha
  obtain ⟨hl,hr,_⟩ := (s.p i).spaceIn a.1
  simp only [Allocation.headBand,Prod.mk.injEq] at act
  rcases act with ⟨h,⟨rfl,rfl⟩,hp⟩|⟨h,⟨rfl,rfl⟩,hp⟩
  · exact ⟨(s.p i).heads _ (by linarith only [hl,h]),.inl ⟨rfl,rfl,hp⟩⟩
  · exact ⟨(s.p i).heads _ (by linarith only [hr,h]),.inr ⟨rfl,rfl,hp⟩⟩

theorem tcut {a : s.A} {g g' : Gate n}
    (ht : 0 < a.2.val) (hu : a.2.val ≤ x a.1) (ha : s.tail a i = some (g,g')) :
    (a.1.1 ∈ (f i).zone ∧ a.1.2 ∉ (f i).zone) ∧
    ((g = (i,2) ∧ g' = (i,1) ∧ a.2.val ≤ (s.p i).takeOut a.1) ∨
     (g = (i,0) ∧ g' = (i,0) ∧ a.2.val ≤ (s.p i).leave a.1)) := by
  have act := Bands.used ((s.p i).tailBand i a.1) ht hu ha
  simp only [Allocation.tailBand] at act
  obtain ⟨h,he,hp⟩ := act.resolve_right (fun h => (lt_irrefl _ h.1))
  refine ⟨(s.p i).tails _ h,?_⟩
  split at he
  · rename_i hz
    rw [hz,add_zero] at hp
    cases he
    exact .inr ⟨rfl,rfl,hp⟩
  · rename_i hz
    rw [((s.p i).separate a.1).resolve_right hz,zero_add] at hp
    cases he
    exact .inl ⟨rfl,rfl,hp⟩

theorem heq (a : s.A) (i : Fin n) :
    s.line.right (Layout.center n) (a,(Fin.natAdd n i).castSucc) = a.1.2 :=
  ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))

theorem teq (a : s.A) (i : Fin n) :
    s.line.right (Layout.center n) (a,(Fin.castAdd n i.rev).castSucc) = a.1.1 :=
  ite_eq_left i.rev.isLt

theorem mandatory_in (i : Fin n) {e : s.E} (he : (s.line.wire e).2 = .inr (i,0))
    (h : s.right e ≠ 0) : s.line.right (Layout.center n) e ∈ M ↔ (f i).i ∈ M := by
  obtain ⟨d,hd,h'⟩ := s.outgoing _ (s.required i)
  apply (s.joined _ (s.required i) _ _ he hd h h').2.1
  simp [demand]

theorem mandatory_out (i : Fin n) {e : s.E} (he : (s.line.wire e).1 = .inr (i,0))
    (h : s.left e ≠ 0) : s.line.left (Layout.center n) e ∈ M ↔ (f i).i ∈ M := by
  obtain ⟨d,hd,h'⟩ := s.incoming _ (s.required i)
  exact (s.joined _ (s.required i) _ _ hd he h' h).1.symm.trans (s.mandatory_in i hd h')

end Relaxed

end ATSP.Deletion
