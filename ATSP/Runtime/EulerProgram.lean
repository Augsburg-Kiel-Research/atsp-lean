/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerExpand

/-! # The traversal input and its copy bound from the vertex enumeration -/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Network

abbrev Input (A : Type) := List A × A × A × A × List A × List (Row A)

def limit (n : ℕ) := 3*(n*n+n)+1

def execute {A : Type} [DecidableEq A] (p : Input A) :=
  program p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 (limit p.1.length) p.2.2.2.2.2

variable {V U E : Type*} {A : Type} [DecidableEq V] [Fintype V] [Fintype E]
    [DecidableEq A] {C : Circuit U E} {z : E → ℚ} {w : E → List V}
    {ids : List E} {order : List V}

def encode (f : V ↪ A) (order : List V) (s t u : V) (l : List V)
    (ids : List E) (z : E → ℚ) (src : E → V) (w : E → List V) : Input A :=
  (order.map f,f s,f t,f u,l.map f,(rows ids z src w).map (label f))

theorem limit_le (full : ∀ i, i ∈ order) :
    limit (Fintype.card V) ≤ limit order.length := by
  have hn : Fintype.card V ≤ order.length := by
    have hu : order.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i =>
      List.mem_toFinset.mpr (full i))
    rw [← Finset.card_univ,← hu]
    exact List.toFinset_card_le order
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.mul_le_mul hn hn) hn)) 1

theorem execute_eq (f : V ↪ A) (s t u : V) (l : List V) (site : U → V)
    (ho : ∀ i, i ∈ order) (nd : ids.Nodup) (full : ∀ i, i ∈ ids) (hi : ∀ i, ∃ k : ℕ, z i = k)
    (hle : ∀ i, w i ≠ [] → z i ≤ (limit (Fintype.card V) : ℚ)) :
    execute (encode f order s t u l ids z (fun i => site (C.edge i).1) w) =
      (shortcut s t (euler order s (visits u l + C.result z site w))).map f := by
  apply program_eq f order s t u l site nd full hi
  intro i h
  refine (hle i h).trans (Nat.cast_le.mpr ?_)
  simpa only [encode,List.length_map] using limit_le ho

end ATSP.Runtime.EulerStack
