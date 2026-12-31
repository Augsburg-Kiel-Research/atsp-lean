/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Iteration
import Mathlib.Tactic.Linarith

/-! # Cost comparisons in the initial directed ordering -/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*} (c : DirectedMetric V)

/-- Return the inserted list and the number of directed cost comparisons. -/
def tracedPlace (x : V) : List V → List V × ℕ
  | [] => ([x],0)
  | y::ys =>
    if c.cost x y ≤ c.cost y x then (x::y::ys,1)
    else
      let z := tracedPlace x ys
      (y::z.1,z.2+1)

def tracedOrient : List V → List V × ℕ
  | [] => ([],0)
  | x::xs =>
    let z := tracedOrient xs
    let w := tracedPlace c x z.1
    (w.1,z.2+w.2)

theorem tracedPlace_spec (x : V) (xs : List V) :
    (tracedPlace c x xs).1 = place c x xs ∧ (tracedPlace c x xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_refl _⟩
  | cons y ys ih =>
    rw [tracedPlace,place]
    split
    · exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
    · exact ⟨congrArg (y :: ·) ih.1,Nat.succ_le_succ ih.2⟩

theorem tracedOrient_spec (xs : List V) :
    (tracedOrient c xs).1 = orient c xs ∧
    2*(tracedOrient c xs).2 + xs.length ≤ xs.length * xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_refl _⟩
  | cons x xs ih =>
    simp only [tracedOrient,ih.1,orient,List.length_cons]
    have hp := tracedPlace_spec c x (orient c xs)
    rw [(orient_perm c xs).length_eq] at hp
    exact ⟨hp.1,by nlinarith only [ih.2,hp.2]⟩

end ATSP.Reduction
