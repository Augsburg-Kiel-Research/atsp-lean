/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxOrder
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # Reading a permutation from a binary matrix

Search each row for its unique one, using a supplied enumeration of the
indices. The inverse uses the same scan on columns. Neither search needs
an enumeration of permutations.
-/

@[expose] public section
namespace ATSP.Runtime.Assignment
open Finset

variable {U : Type} [Fintype U] (o : BoxLP.Order U)

def single (w : U → ℚ) : Prop :=
  (∑ i, w i) = 1 ∧ ∀ i, w i = 0 ∨ w i = 1

/-- A scan of at most `Fintype.card U` entries. -/
def scan (w : U → ℚ) (u : U) : U :=
  (o.items.find? (fun i => decide (w i = 1))).getD u

theorem hit {w : U → ℚ} (h : single w) (u : U) : w (scan o w u) = 1 := by
  unfold scan
  cases he : o.items.find? (fun i => decide (w i = 1)) with
  | none =>
    have zero : ∑ i, w i = 0 := by
      apply sum_eq_zero
      intro i _
      have hn := List.find?_eq_none.mp he i (o.full i)
      exact (h.2 i).resolve_right (fun hi => hn (decide_eq_true hi))
    exact absurd (zero.symm.trans h.1) zero_ne_one
  | some i =>
    have found := List.find?_some he
    exact of_decide_eq_true found

variable [DecidableEq U]

theorem miss {w : U → ℚ} (h : single w) (u : U) {i : U} (hi : i ≠ scan o w u) :
    w i = 0 := by
  have bal := sum_erase_add _ w (mem_univ (scan o w u))
  have nn (j : U) : 0 ≤ w j := (h.2 j).elim (fun hj => hj.ge) (fun hj => zero_le_one.trans_eq hj.symm)
  have le := single_le_sum (f := w) (fun j _ => nn j)
    (mem_erase.mpr ⟨hi,mem_univ i⟩)
  rw [h.1,hit o h u] at bal
  exact le_antisymm (by linarith only [bal,le]) (nn i)

theorem read_unique {w : U → ℚ} (h : single w) (u : U) {i : U} (hi : w i = 1) :
    scan o w u = i := by
  by_contra ne
  exact zero_ne_one ((miss o h u (Ne.symm ne)).symm.trans hi)

variable {a : U → U → ℚ}

def readMatrix (a : U → U → ℚ) (row : ∀ i, single (a i))
    (col : ∀ j, single (fun i => a i j)) : Equiv.Perm U where
  toFun i := scan o (a i) i
  invFun j := scan o (fun i => a i j) j
  left_inv i := read_unique o (col _) _ (hit o (row i) i)
  right_inv j := read_unique o (row _) _ (hit o (col j) j)

theorem read_cost (row : ∀ i, single (a i)) (col : ∀ j, single (fun i => a i j))
    (d : U → U → ℚ) :
    ∑ i, d i (readMatrix o a row col i) = ∑ i, ∑ j, d i j * a i j := by
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (scan o (a i) i) (mem_univ _)]
  · rw [hit o (row i) i,mul_one]
    rfl
  · intro j _ hj
    rw [miss o (row i) i hj,mul_zero]

end ATSP.Runtime.Assignment
