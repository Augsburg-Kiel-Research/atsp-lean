/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Piece

/-!
# Bounding the size of the stored walks

Even two sets that overlap may be paired by the enumeration. Shortcut each
piece after selecting a winner, preserving both endpoints and all visited
vertices. This prevents growth of the stored walks under repeated gluing.
-/

@[expose] public section
namespace ATSP.Reduction
open Network

variable {V : Type*} [DecidableEq V]

def Piece.slim (p : Piece V) : Piece V :=
  ⟨p.start,shortcut p.start p.stop p.tail ++ [p.stop]⟩

theorem Piece.slim_ends (p : Piece V) : p.slim.ends = p.ends := by
  unfold slim ends
  rw [show (Piece.mk p.start (shortcut p.start p.stop p.tail ++ [p.stop])).stop = p.stop
    from finish_last _ _ _]

theorem Piece.slim_cost (c : DirectedMetric V) (p : Piece V) :
    p.slim.cost c ≤ p.cost c := by
  simp only [slim,cost,charge_last]
  rw [charge_eq_walkCost]
  exact shortcut_cost c ((List.dedup_sublist _).trans List.filter_sublist) _ _

theorem Piece.slim_visits (p : Piece V) : p.visits ⊆ p.slim.visits := by
  intro i hi
  by_cases hs : i = p.start
  · exact hs ▸ List.mem_cons_self
  by_cases ht : i = p.stop
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr ht))
  have hm := (List.mem_cons.mp hi).resolve_left hs
  simp [slim,visits,shortcut,hs,ht,hm]

theorem slim_ports (ps : List (Piece V)) : ports (ps.map Piece.slim) = ports ps := by
  simp [ports,Function.comp_def,Piece.slim_ends]

theorem slim_bill (c : DirectedMetric V) (ps : List (Piece V)) :
    bill c (ps.map Piece.slim) ≤ bill c ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [List.map_cons,bill_cons,bill_cons]
    exact add_le_add (p.slim_cost c) ih

theorem Covers.slim {U : Finset V} {ps : List (Piece V)} (h : Covers U ps) :
    Covers U (ps.map Piece.slim) := by
  intro i hi
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp (h i hi)
  exact List.mem_flatMap.mpr ⟨p.slim,List.mem_map.mpr ⟨_,hp,rfl⟩,p.slim_visits hm⟩

theorem slim_length [Fintype V] (ps : List (Piece V)) :
    (trace (ps.map Piece.slim)).length ≤ ps.length*(Fintype.card V+2) := by
  induction ps with
  | nil => simp [trace]
  | cons p ps ih =>
    have hh : (shortcut p.start p.stop p.tail).length ≤ Fintype.card V :=
      (List.nodup_dedup _).length_le_card
    rw [List.map_cons,trace_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simp only [Piece.slim,Piece.visits,List.length_cons,List.length_append,List.length_nil]
    omega

end ATSP.Reduction
