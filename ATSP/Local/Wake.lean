/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Threshold
import Mathlib.Data.Finset.Max

/-! # The unique low ancestor used at a fixed pattern -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {F : Control f S} {i j k : Fin n} {P : Finset ℚ} {σ τ : ℚ}

def Shut (F : Control f S) (P : Finset ℚ) (i j : Fin n) :=
  Awake F (low F P) i ∧ low F P i ∧ F.Above i j

theorem Shut.sleep (h : Shut F P i j) : ¬Awake F (low F P) j :=
  fun awake => awake i h.2.2 h.2.1

theorem Shut.unique (h : Shut F P i j) (h' : Shut F P k j) : i = k := by
  rcases lt_trichotomy i k with lt|eq|gt
  · exact False.elim (h'.1 i (F.comparable h.2.2 h'.2.2 lt) h.2.1)
  · exact eq
  · exact False.elim (h.1 k (F.comparable h'.2.2 h.2.2 gt) h'.2.1)

theorem shut_exists (off : ¬Awake F (low F P) j) : ∃ i, Shut F P i j := by
  classical
  unfold Awake at off
  push Not at off
  obtain ⟨i,hi,hl⟩ := off
  obtain ⟨k,hk,hmin⟩ := exists_min_image
    (univ.filter fun k => F.Above k j ∧ low F P k) Fin.val
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hl⟩⟩
  obtain ⟨ha,hb⟩ := (mem_filter.mp hk).2
  exact ⟨k,fun l hlt hlow => hlt.1.not_ge
    (hmin l (mem_filter.mpr ⟨mem_univ _,F.trans hlt ha,hlow⟩)),hb,ha⟩

end ATSP.Local
