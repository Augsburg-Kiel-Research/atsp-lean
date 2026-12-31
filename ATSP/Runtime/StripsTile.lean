/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.StripsPair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Explicit lower and upper strips on an arc end

The upper strip starts at the arc weight minus the selected amount.
The offset for that scan and all endpoints have polynomial bit length
even when the gate fractions have unrelated denominators.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Strips.Tiles
open Finset Network Network.Portions Network.Stages Scaled Compact Local

universe u
variable {V : Type u} [Fintype V] {τ : ℚ} {cap : Port V → ℚ} {gs : List (G V)}
    {p : Plan cap τ} {q r : Port V} {m : ℚ} {k d : ℕ}

def amount (gs : List (G V)) (p : Plan cap τ) (q : Port V) :=
  (gs.map (p.arrive q)).sum

def points (gs : List (G V)) (p : Plan cap τ) (q r : Port V) (m : ℚ) : List ℚ :=
  Strips.points gs p q 0 ++ Strips.points gs p r (m - amount gs p r)

def act (gs : List (G V)) (p : Plan cap τ) (q r : Port V) (m t : ℚ) : Action (G V) :=
  if t ≤ amount gs p q then Strips.act gs p q 0 t
  else Strips.act gs p r (m - amount gs p r) t

theorem length (gs : List (G V)) (p : Plan cap τ) (q r : Port V) (m : ℚ) :
    (points gs p q r m).length = 2 * (2 * gs.length + 1) := by
  rw [points,List.length_append,points_length,points_length,← two_mul]

/-- Bit length of the initial offset, plus the accumulation on the upper strip. -/
def width (g k d : ℕ) := d + (k+1) * g + 1 + (k+1) * g

theorem amount_bits (ha : ∀ g, Bits (p.arrive q g) k) (gs : List (G V)) :
    Bits (amount gs p q) ((k+1) * gs.length) := by
  induction gs with
  | nil => exact Bits.zero _
  | cons g gs ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact ((ha g).add ih).mono (by omega)

theorem bits (ha : ∀ a g, Bits (p.arrive a g) k) (hl : ∀ a g, Bits (p.depart a g) k)
    (hm : Bits m d) {t : ℚ} (ht : t ∈ points gs p q r m) :
    Bits t (width gs.length k d) := by
  rcases List.mem_append.mp ht with h|h
  · exact (points_bits (ha q) (hl q) (Bits.zero 0) h).mono (by unfold width; omega)
  · exact points_bits (ha r) (hl r) (hm.sub (amount_bits (ha r) gs)) h

variable [DecidableEq V]

theorem amount_eq (full : ∀ g, g ∈ gs) (hd : gs.Nodup) (p : Plan cap τ) (q : Port V) :
    amount gs p q = p.selected q := by
  rw [amount,← List.sum_toFinset _ hd,complete full]
  rfl

theorem lower (full : ∀ g, g ∈ gs) (hd : gs.Nodup) {t : ℚ}
    (ht : 0 < t) (hm : t ≤ p.selected q) : act gs p q r m t ≠ none := by
  rw [act,amount_eq full hd,ite_eq_left hm,select full hd,zero_add]
  exact ⟨ht,hm⟩

theorem used (full : ∀ g, g ∈ gs) (hd : gs.Nodup) {t : ℚ} {g h : G V}
    (he : act gs p q r m t = some (g,h)) :
    (0 < p.arrive q g ∧ 0 < p.depart q h ∧ t ≤ p.selected q) ∨
    (0 < p.arrive r g ∧ 0 < p.depart r h ∧ m - p.selected r < t) := by
  rw [act,amount_eq full hd,amount_eq full hd] at he
  split at he
  · next le =>
    obtain ⟨hg,hh,_⟩ := Strips.used full hd he
    exact .inl ⟨hg,hh,le⟩
  · obtain ⟨hg,hh,hs,_⟩ := Strips.used full hd he
    exact .inr ⟨hg,hh,hs⟩

theorem value (full : ∀ g, g ∈ gs) (hd : gs.Nodup) (hs : p.selected q + p.selected r ≤ m)
    (o : Bool) (f : G V → ℚ) (t : ℚ) :
    tapValue o f (act gs p q r m t) = tapValue o f (Strips.act gs p q 0 t) +
      tapValue o f (Strips.act gs p r (m - amount gs p r) t) := by
  rw [act,amount_eq full hd,amount_eq full hd]
  split
  · next ht =>
    have he : Strips.act gs p r (m - p.selected r) t = none := by
      by_contra hn
      have hh := ((select full hd _ _ _ _).mp hn).1
      linarith only [ht,hs,hh]
    simp [he,tapValue]
  · next ht =>
    have he : Strips.act gs p q 0 t = none := by
      by_contra hn
      have hh := ((select full hd _ _ _ _).mp hn).2
      linarith only [ht,hh]
    simp [he,tapValue]

theorem recover (full : ∀ g, g ∈ gs) (hd : gs.Nodup) {x : Amount V}
    {e : V × V} {C : Finset ℚ} (hc : 0 ∈ C)
    (ha : (points gs p q r (x e)).toFinset ⊆ C)
    (hs : p.selected q + p.selected r ≤ x e) (o : Bool) (f : G V → ℚ) :
    (∑ i : C, portion C x (e,i) * tapValue o f (act gs p q r (x e) i)) =
      (∑ g, side p o q g * f g) + ∑ g, side p o r g * f g := by
  rw [points,List.toFinset_append] at ha
  obtain ⟨hl,hr⟩ := union_subset_iff.mp ha
  simp only [value full hd hs,mul_add,sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Strips.recover full hd hc hl le_rfl (by linarith only [hs,Tile.nn p r]) o f)
    (Strips.recover full hd hc hr (by rw [amount_eq full hd]; linarith only [hs,Tile.nn p q])
      (by rw [amount_eq full hd,sub_add_cancel]) o f)

end ATSP.Runtime.Strips.Tiles
