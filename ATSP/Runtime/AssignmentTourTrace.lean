/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTourOrder
public import ATSP.Cover.LogBound

/-! # Assignment calls in the logarithmic tour

Record each active set with its selected permutation. Summing the attached
arcs reproduces the circulation used in the tour. The number of active
vertices over the whole sequence is at most twice the initial size.
-/

@[expose] public section
namespace ATSP.Runtime.Assignment
open Finset Cover

variable {V : Type} [DecidableEq V]

structure Round (pick : Selector V) where
  active : Finset V
  big : 2 ≤ active.card
  cover : Equiv.Perm active
  chosen : cover = pick.get active big

variable (rank : V → ℕ) (pick : Selector V)

def rounds : ℕ → Finset V → List (Round pick)
  | 0, _ => []
  | k + 1, A =>
    if h : 2 ≤ A.card then
      let σ := pick.get A h
      ⟨A,h,σ,rfl⟩ :: rounds k (representatives rank σ)
    else []

theorem rounds_sum (k : ℕ) (A : Finset V) :
    ((rounds rank pick k A).map (fun r => arcs r.cover)).sum = gather rank pick k A := by
  induction k generalizing A with
  | zero => simp [rounds,gather]
  | succ k ih =>
    by_cases h : 2 ≤ A.card <;> simp [rounds,gather,h,ih]

theorem rounds_bound (k : ℕ) (A : Finset V) :
    (rounds rank pick k A).length ≤ k ∧
    ((rounds rank pick k A).map (fun r => r.active.card)).sum ≤ 2 * A.card := by
  induction k generalizing A with
  | zero => simp [rounds]
  | succ k ih =>
    by_cases h : 2 ≤ A.card
    · obtain ⟨len,sz⟩ := ih (representatives rank (pick.get A h))
      have half := representatives_half rank (pick.get A h)
      simp only [rounds,dite_eq_left h,List.length_cons,List.map_cons,List.sum_cons]
      exact ⟨Nat.succ_le_succ len,by omega⟩
    · simp [rounds,h]

variable [Fintype V]

/-- Count vertices in the subdivided flow instances across all rounds. -/
theorem rounds_dimension (k : ℕ) (A : Finset V) (o : BoxLP.Order V) :
    ((rounds rank pick k A).map
      (fun r => dimension (o.restrict r.active).items.length)).sum ≤
      2 * A.card * (Fintype.card V + 3) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (rounds_bound rank pick k A).2)
  generalize rounds rank pick k A = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,BoxLP.Order.length,Fintype.card_coe]
    rw [Nat.add_mul]
    refine Nat.add_le_add ?_ (by simpa only [BoxLP.Order.length,Fintype.card_coe] using ih)
    rw [dimension_eq,Nat.mul_add,Nat.mul_comm 3]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_univ _)) _

end ATSP.Runtime.Assignment
