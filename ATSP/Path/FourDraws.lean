/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Rows
public import ATSP.Path.Cubic
public import ATSP.Path.Median
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The four draws of Appendix I.3

For every ordered triple, the exit marginal in the exterior assignment is
exactly its original law. The permutation may depend on all four labels.
Only after eliminating it by a pointwise inequality do we take expectations.
-/

@[expose] public section
namespace ATSP.Path
open Finset Rows

variable {V E F : Type*} [Fintype F] [Fintype E]
variable {w β : F → ℚ} {z : F → F → ℚ}

def draw (i j k l : F) (r : Fin 4) :=
  if r = 0 then l else if r = 1 then i else if r = 2 then j else k

private theorem four_sum (f : Fin 4 → ℚ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change f 0 + (f 1 + (f 2 + f 3)) = _
  ac_rfl

theorem assignment_rows (Q : Ports V F) (d : DirectedMetric V) (h : Rows w z)
    (hc : ∀ i j, w i - z i j + β j - β i ≤ d.cost (Q.loc i) (Q.loc j))
    (i j k l : F) (u : V) (σ : Equiv.Perm (Fin 4)) (hs : ∀ r, σ r ≠ r) :
    row w z i j k l + row w z j i k l + row w z k i j l + β l - highestOfThree β i j k ≤
      tourCost d (Q.loc ∘ draw i j k i) u (Q.loc l) σ := by
  let f := draw i j k l
  let p := β ∘ f
  let Z := Q.loc ∘ draw i j k i
  let c (r : Fin 4) := transition d Z u (Q.loc l) r (σ r)
  have he (r : Fin 4) (hr : r ≠ 0) : c r = d.cost (Q.loc (f r)) (Q.loc (f (σ r))) := by
    by_cases hn : σ r = 0 <;> simp [c,transition,Z,f,draw,hr,hn]
  have step (r : Fin 4) (hr : r ≠ 0) (t : ℚ) (ht : t ≤ w (f r) - z (f r) (f (σ r))) :
      t + p (σ r) - p r ≤ c r := by
    rw [he _ hr]
    exact (sub_le_sub (add_le_add_left ht _) le_rfl).trans (hc _ _)
  have lead : p (σ 0) - highestOfThree β i j k ≤ c 0 := by
    refine le_trans (sub_nonpos.mpr ?_) (transition_nonneg _ _ _ _ _ _)
    have h₀ := (show ∀ n : Fin 4, n ≠ 0 → n = 1 ∨ n = 2 ∨ n = 3 by decide) _ (hs 0)
    rcases h₀ with e|e|e <;> rw [e]
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have one : row w z i j k l + p (σ 1) - p 1 ≤ c 1 := by
    refine step _ (by decide) _ ?_
    obtain ⟨a,b,c'⟩ := h.row_le i j k l
    have h₁ := (show ∀ n : Fin 4, n ≠ 1 → n = 2 ∨ n = 3 ∨ n = 0 by decide) _ (hs 1)
    rcases h₁ with e|e|e <;> rw [e]
    · exact a
    · exact b
    · exact c'
  have two : row w z j i k l + p (σ 2) - p 2 ≤ c 2 := by
    refine step _ (by decide) _ ?_
    obtain ⟨a,b,c'⟩ := h.row_le j i k l
    have h₂ := (show ∀ n : Fin 4, n ≠ 2 → n = 1 ∨ n = 3 ∨ n = 0 by decide) _ (hs 2)
    rcases h₂ with e|e|e <;> rw [e]
    · exact a
    · exact b
    · exact c'
  have three : row w z k i j l + p (σ 3) - p 3 ≤ c 3 := by
    refine step _ (by decide) _ ?_
    obtain ⟨a,b,c'⟩ := h.row_le k i j l
    have h₃ := (show ∀ n : Fin 4, n ≠ 3 → n = 1 ∨ n = 2 ∨ n = 0 by decide) _ (hs 3)
    rcases h₃ with e|e|e <;> rw [e]
    · exact a
    · exact b
    · exact c'
  have hp := Equiv.sum_comp σ p
  rw [four_sum,four_sum] at hp
  change _ ≤ ∑ r, c r
  rw [four_sum]
  linarith only [lead,one,two,three,hp,show p 0 = β l from rfl]

variable [Fintype V] [DecidableEq V] {x : Amount V}

theorem three_rows (P : Ports V E) (Q : Ports V F) (hx : TourFeasible (closed P Q x))
    (c : V → V → ℚ) (d : DirectedMetric V)
    (ha : ∀ i j, 0 < x (i,j) → d.cost i j ≤ c i j)
    (h : Rows w z) (hc : ∀ i j, w i - z i j + β j - β i ≤ d.cost (Q.loc i) (Q.loc j))
    (i j k : F) :
    Q.law.mean (row w z i j k) + Q.law.mean (row w z j i k) + Q.law.mean (row w z k i j) +
      Q.law.mean β - highestOfThree β i j k ≤ price c x := by
  let Z := Q.loc ∘ draw i j k i
  obtain ⟨r,σ,hr,_,hσ,hcost⟩ := exterior_assignment P Q hx c d ha Z (by decide)
  let g (l) := row w z i j k l + row w z j i k l + row w z k i j l + β l -
    highestOfThree β i j k
  have he : Q.law.mean g = ∑ a, r a * g a.2 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,hr.col]
    rfl
  have hb : Q.law.mean g ≤ price c x := by
    rw [he]
    exact le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (assignment_rows Q d h hc i j k a.2 (P.loc a.1) (σ a) (hσ a)) (hr.nonneg _)) hcost
  simp only [g,Ports.sub,Ports.add,Ports.const] at hb
  exact hb

theorem sample_bound (P : Ports V E) (Q : Ports V F) (hx : TourFeasible (closed P Q x))
    (c : V → V → ℚ) (d : DirectedMetric V)
    (ha : ∀ i j, 0 < x (i,j) → d.cost i j ≤ c i j)
    (h : Rows w z) (hc : ∀ i j, w i - z i j + β j - β i ≤ d.cost (Q.loc i) (Q.loc j)) :
    (72 / 25 - 24 / 125) * Q.law.mean w -
      2 * (72 / 25) * Q.law.mean (fun i => Q.law.mean (z i)) ≤ price c x + loss Q.law β := by
  let f (i j k : F) := Q.law.mean (row w z i j k)
  have h₁ := Q.law.triple_mono (three_rows P Q hx c d ha h hc)
  rw [Ports.triple_sub,Ports.triple_add,Ports.triple_add,Ports.triple_add,
    Ports.triple_const,Ports.triple_const,Q.law.triple_swap f,Q.law.triple_cycle f] at h₁
  refine (h.total Q.law).trans ?_
  unfold loss
  unfold f at h₁
  linarith

end ATSP.Path
