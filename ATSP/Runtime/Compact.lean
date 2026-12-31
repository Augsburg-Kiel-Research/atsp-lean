/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactPricing
public import ATSP.Runtime.CompactBits
import Mathlib.Tactic.Linarith

/-! # The polynomial size cut programs used by the algorithm

The initial problems use the same coefficient pattern and objective.
The subtree problem has zero objective, since every feasible answer
has the required boundary values and reverse cut bounds. All assertions
in this file are independent of how ties in the solver are broken.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Matrix

variable {V : Type*} [DecidableEq V] [Fintype V] {T N : Finset V} {s t : V}
    {x φ : Amount V} {rank : V → ℕ} {c : DirectedMetric V}

theorem tour_solver (r : V) (c : DirectedMetric V) :
    (∃ z, Optimal (tour r) c z) ∧ ∀ z, Optimal (tour r) c z →
      TourFeasible (project z) ∧
      (∀ u, TourFeasible u → price c.cost (project z) ≤ price c.cost u) ∧
      ∃ (Y : Prices.Shore {r} → ℚ) (π : V → ℚ),
        Prices.System 0 (Prices.arcCost c) (project z) Y π := by
  obtain ⟨x,hx,hm,_⟩ := Prices.tour c r
  obtain ⟨z,hz,_⟩ := (tour_optimum r c x).mpr ⟨hx,hm⟩
  refine ⟨⟨z,hz⟩,fun v hv => ?_⟩
  obtain ⟨hu,le⟩ := (tour_optimum r c _).mp ⟨v,hv,rfl⟩
  exact ⟨hu,le,Optimal.system (B := {r}) (d := 0) hv⟩

theorem path_solver (hst : s ≠ t) (c : DirectedMetric V) :
    (∃ z, Optimal (path s t) c z) ∧ ∀ z, Optimal (path s t) c z →
      PathFeasible s t (project z) ∧
      (∀ u, PathFeasible s t u → price c.cost (project z) ≤ price c.cost u) ∧
      ∃ (Y : Prices.Shore {s,t} → ℚ) (π : V → ℚ),
        Prices.System (Prices.terminals s t) (Prices.arcCost c) (project z) Y π := by
  obtain ⟨x,hx,hm,_⟩ := Prices.path c hst
  obtain ⟨z,hz,_⟩ := (path_optimum hst c x).mpr ⟨hx,hm⟩
  refine ⟨⟨z,hz⟩,fun v hv => ?_⟩
  obtain ⟨hu,le⟩ := (path_optimum hst c _).mp ⟨v,hv,rfl⟩
  exact ⟨hu,le,Optimal.system (B := {s,t}) (d := Prices.terminals s t) hv⟩

/-- The constant-rank cut adjustment can be performed by one compact
feasibility query. Reverse exits are high throughout the whole subtree. -/
theorem low_solver (hx : TourFeasible x) (sp : Rank.Split rank N x φ)
    (ht : T.Nonempty) (hp : T ≠ univ) (hs : T ⊆ N)
    (localRank : ∀ i ∈ T, ∀ j ∈ T, rank i = rank j) (hlt : outgoing φ T < 1/2) :
    let p := subtree T x φ (1 - outgoing φ T)
    (∃ z, p.Feasible z) ∧ ∀ z, p.Feasible z →
      let y := project z
      Subtree.Fixed T x φ y ∧ Rank.Split rank N x y ∧
      Rank.Split rank N (Rank.rev x) (Rank.rev (x-y)) ∧
      ∀ D : Subtree.Part T, 1/2 < outgoing (Rank.rev (x-y)) D.val := by
  obtain ⟨feas,read⟩ := lemma_three hx sp.nonneg sp.le ht hp
    (fun i hi => sp.divergence i (hs hi))
  refine ⟨feas,fun z hz => ?_⟩
  obtain ⟨hy,cut⟩ := read z hz
  have sp' : Rank.Split rank N x (project z) := by
    refine ⟨hy.lower,hy.upper,fun i j he => ?_,fun i j he => ?_,
      fun i hi => (sp.divergence _ hi).trans_eq (hy.balance i).symm⟩
    · exact (hy.same _ fun h => he.ne (localRank i h.1 j h.2)).trans (sp.increasing i j he)
    · exact (hy.same _ fun h => he.ne (localRank j h.2 i h.1)).trans (sp.decreasing i j he)
  exact ⟨hy,sp',sp'.reversed hx,fun D =>
    lt_of_lt_of_le (by linarith : 1/2 < 1 - outgoing φ T) (cut D)⟩

end ATSP.Runtime.Compact
