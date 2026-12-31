/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxRunner
public import ATSP.Runtime.BoundCapped
public import ATSP.Runtime.OptimizeTariff

/-! # The initial primal and pricing computations

The two LP calls are deterministic for the supplied enumerations. In
particular, the second LP uses precisely the primal vector returned by
the first one. A price table has at most n² candidate shores.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Initial
open Finset Compact
open ATSP.Prices.Compact (Point prices pool)

variable {V : Type} [Fintype V] [DecidableEq V] [BoxLP.Order V]
    {B : Finset V} {b : V → ℚ} {c : DirectedMetric V}
    {r s t : V} {enum : BoxLP.Enumeration}

abbrev Output (V : Type) := Amount V × Point V

def primal (enum : BoxLP.Enumeration) (B : Finset V) (b : V → ℚ) (c : DirectedMetric V) :=
  Bound.Capped.solve (BoxLP.solver enum) B b c (Optimize.width (Prices.arcCost c))

def run (enum : BoxLP.Enumeration) (B : Finset V) (b : V → ℚ) (c : DirectedMetric V) :
    Option (Output V) := do
  let z ← primal enum B b c
  let x := project z
  let p ← Optimize.pricePoint (BoxLP.solver enum) B b (Prices.arcCost c) x
  return (x,p)

structure Valid (B : Finset V) (b : V → ℚ) (c : DirectedMetric V) (a : Output V) : Prop where
  bounded : ∀ e, a.1 e ≤ (Capacity.cap (Fintype.card V) : ℚ)
  sys : Prices.System b (Prices.arcCost c) a.1 (prices a.2 B) a.2.π
  size : (pool a.2).card ≤ Fintype.card V ^ 2
  support : ∀ D : Prices.Shore B, prices a.2 B D ≠ 0 → D.val ∈ pool a.2

theorem finish {z : Col V → ℚ} (he : primal enum B b c = some z)
    (hz : Optimal (initial B b) c z)
    (bound : ∀ e, project z e ≤ (Capacity.cap (Fintype.card V) : ℚ)) :
    ∃ p, run enum B b c = some (project z,p) ∧ Valid B b c (project z,p) := by
  obtain ⟨p,hp,sys,size,support⟩ := Optimize.pricePoint_spec (BoxLP.correct enum) hz
  refine ⟨p,?_,bound,sys,size,support⟩
  simp [run,he,hp]

theorem tour (enum : BoxLP.Enumeration) (c : DirectedMetric V) (r : V) :
    ∃ a, run enum {r} 0 c = some a ∧ Valid {r} 0 c a ∧ TourFeasible a.1 ∧
      ∀ y, TourFeasible y → price c.cost a.1 ≤ price c.cost y := by
  obtain ⟨z,he,hz,hb⟩ := Bound.Capped.solve_tour (g := c) (BoxLP.correct enum)
    (fun i j => Optimize.width_bits (Prices.arcCost c) (i,j)) r
  obtain ⟨p,eq,hp⟩ := finish (enum := enum) (B := {r}) (b := 0) (c := c) he hz hb
  exact ⟨_,eq,hp,(tour_optimum r c _).mp ⟨z,hz,rfl⟩⟩

theorem path (enum : BoxLP.Enumeration) (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ a, run enum {s,t} (Prices.terminals s t) c = some a ∧
      Valid {s,t} (Prices.terminals s t) c a ∧ PathFeasible s t a.1 ∧
      ∀ y, PathFeasible s t y → price c.cost a.1 ≤ price c.cost y := by
  obtain ⟨z,he,hz,hb⟩ := Bound.Capped.solve_path (g := c) (BoxLP.correct enum)
    (fun i j => Optimize.width_bits (Prices.arcCost c) (i,j)) hst
  obtain ⟨p,eq,hp⟩ := finish (enum := enum) (B := {s,t}) (b := Prices.terminals s t)
    (c := c) he hz hb
  exact ⟨_,eq,hp,(path_optimum hst c _).mp ⟨z,hz,rfl⟩⟩

end ATSP.Runtime.Initial
