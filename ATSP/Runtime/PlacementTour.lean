/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlacementLedger
public import ATSP.Runtime.FlowSolver
public import ATSP.Runtime.TourTraversal

/-! # The cost-scaling solution followed by wire scans and Euler traversal -/

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Placement
open Scaled Deletion Network Finset Attachment Cslib.Algorithms.Lean.TSP

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n m : ℕ} {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin n → Tariff V} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {es : List D.E}

/-- For every indexing of the compiled network and every complete
enumeration of its wires and original vertices, use the actual flow
returned by the solver and locate each gate by the two incidence scans. -/
theorem scaled_tour (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (hv : ∀ i, i ∈ vs) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    (F : Control f (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3)
    (ht : ∀ i, (a i).Covers (D.p i) (f i))
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ) :
    let C := D.program (Path.toll Y) a
    let z := Flow.solve C idx
    let p := place (D := D) (a := a) (d := Path.toll Y) rfl (Flow.solved C idx).rounded r full
    ∃ w : Rendering p a,
      let q := visits u l + C.result z (Rendering.site p) w.walks
      let ys := shortcut r r (euler vs r q)
      Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l +
        (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) ∧
      (euler vs r q).length ≤ tourBudget (Fintype.card V) ∧
      traceCalls vs (fuel q) r q ≤ 2 * tourBudget (Fintype.card V) + 1 := by
  let C := D.program (Path.toll Y) a
  have hz := Flow.solved C idx
  exact traversal hv r sys hs len F hx hσ ht hl hz.rounded hz.bound
    (place (D := D) (a := a) (d := Path.toll Y) rfl hz.rounded r full)

end ATSP.Runtime.Placement
