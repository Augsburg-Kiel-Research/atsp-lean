/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.LayerSize
public import ATSP.Reduction.Oracle

/-!
# Size of the explicit dynamic programming records

The bounds count vertex occurrences. They cover all unpruned pairs as well
as the retained representatives, including overlapping child sets and paths
with repeated or zero-cost arcs.
-/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} {c : DirectedMetric V} {U : Finset V}
    {l : List V} {b n : ℕ} {e : Entry V} {solve : Finset V → V → List V}

theorem direct_length (es : List (V × V)) :
    (trace (es.map Piece.direct)).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,trace_cons,List.length_append,ih]
    simp [Piece.direct,Piece.visits,Nat.mul_succ,add_comm]

theorem repair_size {m : ℕ} (h : ∀ i, (solve U i).length ≤ m) (es : List (V × V)) :
    (trace (repair solve U es)).length ≤ m + 2*es.length + 1 := by
  cases es with
  | nil => simp [repair,trace]
  | cons e es =>
    rw [repair,trace_cons,List.length_append,direct_length]
    have := h e.1
    simp only [attachTour,Piece.visits,List.length_cons,List.length_append,List.length_nil]
    omega

variable [DecidableEq V] [Fintype V]

theorem table_size (h : e ∈ table c solve (states l b) n) :
    (trace e.walks).length ≤ b*(Fintype.card V+2) := by
  have hw : e.walks.length ≤ b := by
    simpa [Entry.key,ports] using states_width (table_fits h).1
  apply le_trans _ (Nat.mul_le_mul_right _ hw)
  cases n <;> rw [table] at h <;> exact prune_size h

theorem layer_size (h : e ∈ layer (table c solve (states l b) n)) :
    (trace e.walks).length ≤ 2*(b*(Fintype.card V+2)) := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨d,hd,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨ps,hp,rfl⟩ := List.mem_map.mp hm
  change (trace ps).length ≤ _
  rw [(mem_splices.mp hp).trace_perm.length_eq,List.length_append,two_mul]
  exact Nat.add_le_add (table_size ha) (table_size hd)

variable {sub : (U : Finset V) → U → List U}

theorem solver_size (h : ∀ U : Finset V, ∀ s : U, Hamiltonian s s (sub U s)) (U : Finset V)
    (i : V) : (embed sub U i).length ≤ Fintype.card V := by
  rw [embed]
  split
  · rename_i hi
    rw [List.length_map]
    exact (h U ⟨i,hi⟩).2.1.length_le_card.trans
      (Fintype.card_le_of_injective (fun v : U => v.val) Subtype.val_injective)
  · exact Nat.zero_le _

theorem leaves_size (h : ∀ U : Finset V, ∀ s : U, Hamiltonian s s (sub U s))
    (hm : e ∈ leaves (embed sub) (states l b)) :
    (trace e.walks).length ≤ Fintype.card V + 2*b + 1 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  apply (repair_size (solver_size h k.1) k.2).trans
  exact Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (states_width hk)) _) _

def vertexBound (N b : ℕ) := max (N+2*b+1) (2*(b*(N+2)))

theorem candidate_size (h : ∀ U : Finset V, ∀ s : U, Hamiltonian s s (sub U s))
    (hm : e ∈ leaves (embed sub) (states l b) ++ layer (table c (embed sub) (states l b) n)) :
    (trace e.walks).length ≤ vertexBound (Fintype.card V) b := by
  rcases List.mem_append.mp hm with hm|hm
  · exact (leaves_size h hm).trans (le_max_left _ _)
  · exact (layer_size hm).trans (le_max_right _ _)

end ATSP.Reduction
