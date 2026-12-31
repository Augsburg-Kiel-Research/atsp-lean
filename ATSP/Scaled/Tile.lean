/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Pairing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The selected lower prefix and upper suffix of each arc end -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [Fintype V] {x : Amount V} {e : V × V} {C : Finset ℚ}
    {τ : ℚ} {cap : Local.Port V → ℚ} {q : Local.Port V}

namespace Tile
variable (p : Local.Plan cap τ) (pair : ∀ q b, Pairing p q b) (q r : Local.Port V) (m : ℚ)

def first := pair q 0
def last := pair r (m - p.selected r)

def points := (first p pair q).points ∪ (last p pair r m).points

theorem size : (points p pair q r m).card ≤ 2 * (2 * Fintype.card (Local.G V) + 1) := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (first p pair q).size (last p pair r m).size)

def act (t : ℚ) : Action (Local.G V) :=
  if t ≤ p.selected q then (first p pair q).act t else (last p pair r m).act t

theorem nn (q : Local.Port V) : 0 ≤ p.selected q := sum_nonneg fun g _ => p.arrive_nn q g

theorem lower {t : ℚ} (ht : 0 < t) (hm : t ≤ p.selected q) : act p pair q r m t ≠ none := by
  rw [act,ite_eq_left hm,Pairing.select,zero_add]
  exact ⟨ht,hm⟩

theorem used {t : ℚ} {g h : Local.G V} (ha : act p pair q r m t = some (g,h)) :
    (0 < p.arrive q g ∧ 0 < p.depart q h ∧ t ≤ p.selected q) ∨
    (0 < p.arrive r g ∧ 0 < p.depart r h ∧ m - p.selected r < t) := by
  unfold act at ha
  split at ha
  · next le =>
    obtain ⟨hg,hh,_⟩ := (first p pair q).used ha
    exact .inl ⟨hg,hh,le⟩
  · obtain ⟨hg,hh,hs,_⟩ := (last p pair r m).used ha
    exact .inr ⟨hg,hh,hs⟩

theorem value (hs : p.selected q + p.selected r ≤ m) (o : Bool) (f : Local.G V → ℚ) (t : ℚ) :
    tapValue o f (act p pair q r m t) = tapValue o f ((first p pair q).act t) +
      tapValue o f ((last p pair r m).act t) := by
  unfold act
  split
  · next ht =>
    have he : (last p pair r m).act t = none := by
      by_contra hn
      have hh := ((last p pair r m).select t).mp hn
      linarith only [ht,hs,hh.1]
    simp [he,tapValue]
  · next ht =>
    have he : (first p pair q).act t = none := by
      by_contra hn
      have hh := ((first p pair q).select t).mp hn
      linarith only [ht,hh.2]
    simp [he,tapValue]

theorem recover (hc : 0 ∈ C) (ha : points p pair q r (x e) ⊆ C)
    (hs : p.selected q + p.selected r ≤ x e) (o : Bool) (f : Local.G V → ℚ) :
    (∑ i : C, portion C x (e,i) * tapValue o f (act p pair q r (x e) i)) =
      (∑ g, side p o q g * f g) + ∑ g, side p o r g * f g := by
  obtain ⟨hl,hr⟩ := union_subset_iff.mp ha
  simp only [value p pair q r _ hs,mul_add,sum_add_distrib]
  exact congrArg₂ (· + ·)
    ((first p pair q).recover hc hl le_rfl (by linarith only [hs,nn p r]) o f)
    ((last p pair r (x e)).recover hc hr (by linarith only [hs,nn p q]) (by linarith) o f)

end Tile

end ATSP.Scaled
