/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxReduce
public import ATSP.Runtime.Hom.Solver
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

/-! # Exact signed LP feasibility from the homogeneous solver

Rows and columns are enumerated by the caller. The machine returns a
list of rationals in that column order. The decoder uses only a list
lookup and rational arithmetic. The solver's time theorem measures the
encoded homogeneous input. Construction and decoding are separate.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.BoxLP
open Finset Matrix Compact WTAP.Frontier

variable {I J : Type} [DecidableEq I] [DecidableEq J] {k : ℕ}
    [Fintype I] [Fintype J] {A : Matrix I J ℚ} {b : I → ℚ}

theorem cast_iff {z : Col I J → ℚ} :
    Hom.Normal (data A b k) (WTAP.Time.Schedule.System.cast z) ↔ Witness A b k z := by
  unfold Hom.Normal WTAP.Time.Schedule.System.cast Witness Normal Zeroes data
  constructor
  · intro h
    refine ⟨fun i => ?_,?_,fun i => ?_⟩
    · change 0 ≤ z i
      exact_mod_cast h.1 i
    · exact_mod_cast h.2.1
    · exact_mod_cast h.2.2 i
  · intro h
    refine ⟨fun i => ?_,?_,fun i => ?_⟩
    · exact_mod_cast (show 0 ≤ z i from h.1 i)
    · exact_mod_cast h.2.1
    · exact_mod_cast h.2.2 i

variable (cols : List (Col I J)) (rows : List (Row I J))

def input (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) :=
  Hom.encode cols rows (data A b k)

def parse (l : List ℚ) (i : Col I J) := l.getD (cols.idxOf i) 0

def solve (A : Matrix I J ℚ) (b : I → ℚ) (k : ℕ) : Option (J → ℚ) :=
  let ans := Hom.answer (input cols rows A b k)
  if ans.1 then some (get (parse cols ans.2)) else none

omit [Fintype I] [Fintype J] in
theorem parse_map (z : Col I J → ℚ) (hc : ∀ i, i ∈ cols) :
    parse cols (cols.map z) = z := by
  funext i
  have hn := List.idxOf_lt_length_of_mem (hc i)
  rw [parse,List.getD_eq_getElem _ _ (by simpa using hn),List.getElem_map,
    List.getElem_idxOf hn]

variable (hn : cols.Nodup) (hc : ∀ i, i ∈ cols) (hr : rows.Nodup) (hd : ∀ i, i ∈ rows)
    (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k)
include hn hc hr hd ha hb

theorem solve_spec :
    (∃ x, solve cols rows A b k = some x ∧ A *ᵥ x ≤ b) ∨
    (solve cols rows A b k = none ∧ ¬ ∃ x, A *ᵥ x ≤ b) := by
  rcases Hom.answer_spec cols rows (data A b k) hn hc hr hd with ⟨z,he,hz⟩|⟨he,hz⟩
  · left
    refine ⟨get z,?_,sound ha hb (cast_iff.mp hz)⟩
    simp [solve,input,he,parse_map cols z hc]
  · right
    refine ⟨by simp [solve,input,he],?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,hz'⟩ := complete ha hb hx
    exact hz ⟨_,cast_iff.mpr hz'⟩

theorem solve_of_feasible {x : J → ℚ} (hx : A *ᵥ x ≤ b) :
    ∃ z, solve cols rows A b k = some z ∧ A *ᵥ z ≤ b :=
  (solve_spec cols rows hn hc hr hd ha hb).resolve_right (fun h => h.2 ⟨_,hx⟩)

end ATSP.Runtime.BoxLP
