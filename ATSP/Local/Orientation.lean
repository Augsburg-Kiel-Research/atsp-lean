/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.MiddleWalk
public import ATSP.Path.Forward
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # The reversed instance at a first potentially low node

The dual potential changes by the prices of the shores containing
the vertex. The support, block and middle walk are reversed, while
coverage and the set of newly visited vertices remain unchanged.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def backwards (Y : Shore B → ℚ) (π : V → ℚ) (v : V) :=
  (∑ R, if v ∈ R.val then Y R else 0) - π v

theorem reverse_system (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) :
    System 0 (arcCost (reverseMetric c)) (rev x) Y (backwards Y π) := by
  refine ⟨h.nonneg,fun R hr => ?_,h.laminar,fun R hr => reversed_strong (h.strong R hr),?_,?_⟩
  · change outgoing x R.val = 1
    rw [cut_balance hx.balance,h.tight R hr]
  · rintro ⟨i,j⟩ hp
    change Prices.charge Y _ (i,j) = arcCost c (j,i)
    rw [← h.cost (j,i) hp]
    have he (R : Shore B) : Y R * enters R.val (j,i) =
        Y R * enters R.val (i,j) + (if i ∈ R.val then Y R else 0) -
          (if j ∈ R.val then Y R else 0) := by
      by_cases hi : i ∈ R.val <;> by_cases hj : j ∈ R.val <;> simp [enters,hi,hj]
    simp only [Prices.charge,backwards,he,sum_add_distrib,sum_sub_distrib]
    ring
  · rw [arc_price]
    change _ = price (fun i j => c.cost j i) (rev x)
    rw [reverse_price,← arc_price,← h.total]
    simp [Prices.value]

omit [DecidableEq V] [Fintype V] in
theorem reverse_cell (ht : Cell x Y S T) : Cell (rev x) Y S T :=
  ⟨ht.disjoint,reversed_strong ht.strong,ht.uniform⟩

omit [DecidableEq V] [Fintype V] in
theorem reverse_block (ht : Block x Y S T) : Block (rev x) Y S T :=
  ⟨reverse_cell ht.toCell,ht.inhabited,fun U hu => ht.maximal U (reverse_cell hu)⟩

theorem reverse_candidate (H : Candidate (rev x) T) (Y : Shore B → ℚ) (S : Finset V) :
    ∃ G : Candidate x T, G.start = H.stop ∧ G.stop = H.start ∧
      G.start.val :: G.trail = (H.start.val :: H.trail).reverse ∧
      coverage (residual Y S) G.start G.trail = coverage (residual Y S) H.start H.trail := by
  obtain ⟨l,hl,eq,_⟩ := reverse_cost (localPrice Y S T 1) H.path
  exact ⟨⟨H.stop,H.start,l,hl⟩,rfl,rfl,eq,by simp [coverage,hit,eq,List.toFinset_reverse]⟩

end ATSP.Local
