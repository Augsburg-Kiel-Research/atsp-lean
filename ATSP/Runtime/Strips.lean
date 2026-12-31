/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Pairing
public import ATSP.Runtime.CompactBits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Cumulative gate strips in a prescribed order

Each list entry contributes a right-closed interval. A zero entry adds a
repeated endpoint and is never selected. Both the endpoints and the lookup
use one pass through the same list. The offset may be nonzero.
-/

@[expose] public section
namespace ATSP.Runtime.Strips
open Finset Network Network.Portions Scaled Compact

universe u v
variable {G : Type u} {k d : ℕ}

def endpoints (w : G → ℚ) (b : ℚ) : List G → List ℚ
  | [] => []
  | g :: gs => let c := b + w g; c :: endpoints w c gs

def lookup (w : G → ℚ) (b t : ℚ) : List G → Option G
  | [] => none
  | g :: gs =>
    let c := b + w g
    if b < t ∧ t ≤ c then some g else lookup w c t gs

theorem length (w : G → ℚ) (b : ℚ) (gs : List G) :
    (endpoints w b gs).length = gs.length := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih => simp only [endpoints,List.length_cons,ih]

/-- Every intermediate accumulator is an endpoint, except for the initial offset. -/
theorem bits {w : G → ℚ} (hw : ∀ g, Bits (w g) k) {b : ℚ} (hb : Bits b d)
    {t : ℚ} {gs : List G} (ht : t ∈ endpoints w b gs) :
    Bits t (d + (k+1) * gs.length) := by
  induction gs generalizing b d with
  | nil => simp [endpoints] at ht
  | cons g gs ih =>
    have hc := hb.add (hw g)
    rw [List.length_cons,Nat.mul_succ]
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hc.mono (by omega)
    · exact (ih hc ht).mono (by omega)

/-- Specification for the two scans. -/
structure Valid (A : Finset G) (w : G → ℚ) (b : ℚ) (gs : List G) : Prop where
  stop : b + ∑ g ∈ A, w g ∈ insert b (endpoints w b gs).toFinset
  range : ∀ t, lookup w b t gs ≠ none ↔ b < t ∧ t ≤ b + ∑ g ∈ A, w g
  used : ∀ t g, lookup w b t gs = some g → 0 < w g
  recover : ∀ {V : Type v} {x : Amount V} {e : V × V} {C : Finset ℚ},
    0 ∈ C → b ∈ C → (endpoints w b gs).toFinset ⊆ C →
    0 ≤ b → b + ∑ g ∈ A, w g ≤ x e →
    ∀ f : G → ℚ, (∑ i : C, portion C x (e,i) * atGate f (lookup w b i gs)) =
      ∑ g ∈ A, w g * f g

theorem valid [DecidableEq G] {w : G → ℚ} (hw : ∀ g, 0 ≤ w g)
    (b : ℚ) (gs : List G) (hd : gs.Nodup) : Valid.{u,v} gs.toFinset w b gs := by
  induction gs generalizing b with
  | nil =>
    exact ⟨by simp,fun _ => by simp [lookup],fun _ _ h => by contradiction,
      fun _ _ _ _ _ _ => by simp [lookup,atGate]⟩
  | cons g gs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hg : g ∉ gs.toFinset := by simpa using hn
    let c := b + w g
    have h := ih c hd
    have bc : b ≤ c := le_add_of_nonneg_right (hw g)
    have le : c ≤ c + ∑ j ∈ gs.toFinset, w j :=
      le_add_of_nonneg_right (sum_nonneg fun _ _ => hw _)
    have eq : b + ∑ j ∈ (g :: gs).toFinset, w j = c + ∑ j ∈ gs.toFinset, w j := by
      rw [List.toFinset_cons,sum_insert hg,← add_assoc]
    constructor
    · rw [eq,endpoints,List.toFinset_cons]
      exact mem_insert_of_mem h.stop
    · intro t
      rw [eq,lookup]
      change (if b < t ∧ t ≤ c then some g else lookup w c t gs) ≠ none ↔ _
      split
      · next ht => exact iff_of_true (by simp) ⟨ht.1,ht.2.trans le⟩
      · next ht =>
        rw [h.range]
        exact ⟨fun z => ⟨bc.trans_lt z.1,z.2⟩,
          fun z => ⟨lt_of_not_ge fun h => ht ⟨z.1,h⟩,z.2⟩⟩
    · intro t a he
      rw [lookup] at he
      change (if b < t ∧ t ≤ c then some g else lookup w c t gs) = some a at he
      split at he
      · next ht =>
        cases he
        exact (lt_add_iff_pos_right _).mp (ht.1.trans_le ht.2)
      · exact h.used _ _ he
    · intro V x e C h0 hb sub nn hx f
      rw [eq] at hx
      rw [endpoints,List.toFinset_cons] at sub
      obtain ⟨hc,hs⟩ := insert_subset_iff.mp sub
      change c ∈ C at hc
      have part (i : C) : atGate f (lookup w b i (g :: gs)) =
          (if b < i.val ∧ i.val ≤ c then f g else 0) + atGate f (lookup w c i gs) := by
        rw [lookup]
        change atGate f (if b < i.val ∧ i.val ≤ c then some g else lookup w c i gs) = _
        split
        · next ht =>
          have he : lookup w c i gs = none := by
            by_contra he
            exact ht.2.not_gt ((h.range _).mp he).1
          simp [he,atGate]
        · simp
      simp only [part,mul_add,sum_add_distrib,segment h0 hb hc nn bc (le.trans hx),
        h.recover h0 hc hs (nn.trans bc) hx,List.toFinset_cons,sum_insert hg]
      simp [c]

variable [Fintype G] [DecidableEq G] {gs : List G}

theorem complete (h : ∀ g, g ∈ gs) : gs.toFinset = univ := by
  ext g
  simp [h]

theorem count (full : ∀ g, g ∈ gs) (hd : gs.Nodup) : gs.length = Fintype.card G := by
  rw [← List.toFinset_card_of_nodup hd,complete full,card_univ]

def strip (gs : List G) (full : ∀ g, g ∈ gs) (hd : gs.Nodup)
    (w : G → ℚ) (hw : ∀ g, 0 ≤ w g) (b : ℚ) : Strip.{u,v} univ w b := by
  have h : Valid.{u,v} univ w b gs := complete full ▸ valid hw b gs hd
  exact ⟨(endpoints w b gs).toFinset,
    (List.toFinset_card_le _).trans (by rw [length,count full hd,card_univ]),
    h.stop,fun t => lookup w b t gs,h.range,h.used,h.recover⟩

end ATSP.Runtime.Strips
