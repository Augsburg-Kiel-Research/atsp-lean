/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Splice
public import ATSP.Reduction.Normalize
public import ATSP.Reduction.Repair

/-! # Minimum cost representatives of ordered path profiles -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

abbrev State (V : Type*) := Finset V × List (V × V)

structure Entry (V : Type*) where
  group : Finset V
  walks : List (Piece V)

def Entry.key (e : Entry V) : State V := (e.group,ports e.walks)

def Entry.Fits (e : Entry V) (k : State V) : Prop := e.key = k ∧ Covers e.group e.walks

variable [DecidableEq V]

instance (e : Entry V) (k : State V) : Decidable (e.Fits k) := by
  unfold Entry.Fits Covers
  infer_instance

variable (c : DirectedMetric V)

def winner (k : State V) : List (Entry V) → Option (Entry V)
  | [] => none
  | e::es =>
    let w := winner k es
    if e.Fits k then
      match w with
      | none => some e
      | some f => if bill c e.walks ≤ bill c f.walks then some e else some f
    else w

def Entry.slim (e : Entry V) : Entry V := ⟨e.group,e.walks.map Piece.slim⟩

theorem Entry.slim_key (e : Entry V) : e.slim.key = e.key := Prod.ext rfl (slim_ports e.walks)

def prune (states : List (State V)) (es : List (Entry V)) :=
  (states.filterMap (fun k => winner c k es)).map Entry.slim

variable {c} {k : State V} {e : Entry V} {es : List (Entry V)}

theorem winner_fits (h : winner c k es = some e) : e.Fits k := by
  induction es with
  | nil => simp [winner] at h
  | cons a es ih =>
    rw [winner] at h
    dsimp only at h
    split at h
    · rename_i ha
      cases hw : winner c k es with
      | none =>
        rw [hw] at h
        exact (Option.some.inj h) ▸ ha
      | some f =>
        rw [hw] at h
        dsimp only at h
        split at h
        · exact (Option.some.inj h) ▸ ha
        · exact ih (hw.trans h)
    · exact ih h

theorem winner_le (h : e ∈ es) (hf : e.Fits k) :
    ∃ f, winner c k es = some f ∧ bill c f.walks ≤ bill c e.walks := by
  induction es with
  | nil => simp at h
  | cons a es ih =>
    rw [winner]
    dsimp only
    rcases List.mem_cons.mp h with rfl|hm
    · rw [ite_eq_left hf]
      cases winner c k es with
      | none => exact ⟨_,rfl,le_rfl⟩
      | some f =>
        dsimp only
        split
        · exact ⟨_,rfl,le_rfl⟩
        · exact ⟨_,rfl,le_of_not_ge (by assumption)⟩
    · obtain ⟨f,hw,hl⟩ := ih hm
      rw [hw]
      split
      · dsimp only
        split
        · exact ⟨_,rfl,le_trans (by assumption) hl⟩
        · exact ⟨_,rfl,hl⟩
      · exact ⟨_,rfl,hl⟩

variable {states : List (State V)}

theorem prune_fits (h : e ∈ prune c states es) : e.key ∈ states ∧ Covers e.group e.walks := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,hk,hw⟩ := List.mem_filterMap.mp hf
  obtain ⟨h₁,h₂⟩ := winner_fits hw
  rw [Entry.slim_key]
  exact ⟨h₁.symm ▸ hk,h₂.slim⟩

theorem prune_le (hk : k ∈ states) (h : e ∈ es) (hf : e.Fits k) :
    ∃ f ∈ prune c states es, f.key = k ∧ bill c f.walks ≤ bill c e.walks := by
  obtain ⟨f,hw,hl⟩ := winner_le (c := c) h hf
  exact ⟨f.slim,List.mem_map.mpr ⟨f,List.mem_filterMap.mpr ⟨k,hk,hw⟩,rfl⟩,
    f.slim_key.trans (winner_fits hw).1,(slim_bill c _).trans hl⟩

theorem prune_length : (prune c states es).length ≤ states.length := by
  rw [prune,List.length_map]
  exact List.length_filterMap_le _ _

theorem prune_size [Fintype V] (h : e ∈ prune c states es) :
    (trace e.walks).length ≤ e.walks.length*(Fintype.card V+2) := by
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  simp only [Entry.slim,List.length_map]
  exact slim_length _

end ATSP.Reduction
