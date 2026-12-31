/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Circuit

/-! # Reduction of the path bound to two fractional network constructions

The dimensions and labels may depend on the chosen scale and orientation.
The numerical comparison is an obligation on the fractional circuit.
Universal decoding is required only for its integral circulations.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Network Cslib.Algorithms.Lean.TSP

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {s t : V} {c : DirectedMetric V}

structure Program (x : Amount V) (Y : Shore {s,t} → ℚ) {R : Finset V}
    (seed : R → Finset V) where
  U : Type u
  E : Type u
  [vertices : Fintype U]
  [labels : Fintype E]
  [eq : DecidableEq E]
  network : Circuit U E
  decode : ∀ z, network.Rounding z → Nonempty (Drawing network x Y seed z)

attribute [instance] Program.vertices Program.labels Program.eq

def Fractional (c : DirectedMetric V) (s t : V) (μ B : ℚ) : Prop :=
  ∀ {x : Amount V} {Y : Shore {s,t} → ℚ} {π : V → ℚ} {R : Finset V}
    {L : Fin 2 → List V} (hx : PathFeasible s t x)
    (C : Chain hx R) (d : Metrics x) (T : Table x Y) (P : ReturnPlan hx R),
    System (terminals s t) (arcCost c) x Y π → Pair x Y L →
    Representatives x R → Internal Y d →
    ∃ A : Program x Y (fun v => (P.middle v).visits),
      A.network.bill A.network.mass ≤ gateBudget C T d P μ B

theorem Fractional.round {μ B : ℚ} (h : Fractional c s t μ B) : PathRounding c s t μ B := by
  intro x Y π R L hx C d T P H pair hr hd
  obtain ⟨A,hA⟩ := h hx C d T P H pair hr hd
  obtain ⟨y,hy,hb⟩ := round_path A.network A.decode
  exact ⟨y,hy,hb.trans hA⟩

/-- Theorem 3 conditional on the fractional network constructions. -/
theorem path_of_networks (c : DirectedMetric V) (hst : s ≠ t)
    (scaled : Fractional c s t 2.00391259 3.807) (double : Fractional c s t 2 4) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ u, PathFeasible s t u →
      walkCost c.cost s ys t ≤ 8.995130 * price c.cost u :=
  path_of_rounding c hst scaled.round double.round

end ATSP.Path
