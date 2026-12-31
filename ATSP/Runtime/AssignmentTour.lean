/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTourTrace
public import ATSP.Runtime.AssignmentRead
public import ATSP.Runtime.FlowSolver
public import ATSP.Cover.Finite

/-! # The executable logarithmic tour via minimum-cost assignment

The active set inherits its order from the original vertex list. One
cost-scaling solve gives the loopless cover at each round. The existing
halving and Euler traversal lemmas then apply to these particular covers.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime

namespace Assignment

variable {U : Type} [Fintype U] [DecidableEq U]
    (o : BoxLP.Order U) (d : U → U → ℚ) (h : 2 ≤ Fintype.card U)

/-- All capacities are binary and each nonzero price is an input entry. -/
theorem circuit_bits {k : ℕ} (width : ∀ i j, (d i j).num.natAbs ≤ 2^k ∧ (d i j).den ≤ 2^k) :
    Flow.Bits (circuit d h) k := by
  have one : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  constructor
  · rintro (i|⟨i,j⟩)
    · exact one
    · by_cases he : i = j <;> simp [circuit,high,he,one]
  · rintro (i|⟨i,j⟩)
    · exact Nat.zero_le _
    · exact (width i j).1
  · rintro (i|⟨i,j⟩)
    · exact one
    · exact (width i j).2

/-- Read the permutation from the flow on the explicitly numbered graph. -/
def minimum : Equiv.Perm U :=
  permutation o (Flow.solved (circuit d h) (index o))

theorem minimum_free (i : U) : minimum o d h i ≠ i :=
  free o (Flow.solved (circuit d h) (index o)) i

theorem minimum_le (σ : Equiv.Perm U) (hs : ∀ i, σ i ≠ i) :
    ∑ i, d i (minimum o d h i) ≤ ∑ i, d i (σ i) :=
  cheapest o (Flow.solved (circuit d h) (index o)) σ hs

variable {V : Type} [DecidableEq V] (order : BoxLP.Order V) (c : DirectedMetric V)

def selector : Cover.Selector V where
  get A ha := minimum (order.restrict A) (fun i j => c.cost i j) (by rwa [Fintype.card_coe])
  free A ha i := minimum_free _ _ _ i

theorem selector_spec : Cover.Cheapest c (selector order c) :=
  fun A ha σ hs => minimum_le (order.restrict A) (fun i j => c.cost i j)
    (by rwa [Fintype.card_coe]) σ hs

end Assignment

variable {V : Type} [DecidableEq V] [Fintype V] {L : List V}

def logarithmicTour (full : ∀ i, i ∈ L) (c : DirectedMetric V) (r : V) : List V :=
  let order := BoxLP.Order.ofList L full
  Cover.tour order.rank (Assignment.selector order c) order.items r

/-- The selected covers use a logarithmic number of calls. Together the
subdivided networks have at most 2n(n+3) vertices. -/
theorem logarithmicTour_trace (full : ∀ i, i ∈ L) (c : DirectedMetric V) (r : V) :
    let o := BoxLP.Order.ofList L full
    let k := Nat.log 2 (Fintype.card V)
    let rs := Assignment.rounds o.rank (Assignment.selector o c) k Finset.univ
    rs.length ≤ k ∧
    (rs.map (fun q => Assignment.dimension (o.restrict q.active).items.length)).sum ≤
      2 * Fintype.card V * (Fintype.card V + 3) ∧
    logarithmicTour full c r =
      shortcut r r (Network.euler o.items r ((rs.map (fun q => Cover.arcs q.cover)).sum)) := by
  intro o k rs
  refine ⟨(Assignment.rounds_bound o.rank (Assignment.selector o c) k Finset.univ).1,?_,?_⟩
  · simpa only [Finset.card_univ] using
      Assignment.rounds_dimension o.rank (Assignment.selector o c) k Finset.univ o
  · unfold rs
    rw [Assignment.rounds_sum]
    rfl

theorem logarithmicTour_spec (full : ∀ i, i ∈ L) (c : DirectedMetric V) (r : V) :
    Cover.Guarantee c r (logarithmicTour full c r) (Nat.log 2 (Fintype.card V) : ℚ) := by
  let order := BoxLP.Order.ofList L full
  have spec (x : Amount V) (hx : TourFeasible x) :=
    Cover.tour_spec order.rank_injective order.full (Assignment.selector_spec order c)
      (exists_cycleCover c hx) (Cover.nonnegative c hx.nonneg) r
  exact ⟨(spec _ (Cover.full_feasible V)).1,fun x hx => (spec x hx).2⟩

end ATSP.Runtime
