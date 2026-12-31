/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlacementTour
public import ATSP.Runtime.Render

/-! # Solving and expanding the rounded network without choosing routes -/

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
theorem explicit_tour (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (hv : ∀ i, i ∈ vs) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    (F : Control f (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3)
    (ht : ∀ i, Expand.Direct (a i) (D.p i) (f i))
    {edge : V → V → ℚ} (he : edge = Path.toll Y)
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ) :
    let C := D.program (Path.toll Y) a
    let z := Flow.solve C idx
    let p := place (D := D) (a := a) (d := Path.toll Y) rfl (Flow.solved C idx).rounded r full
    let w := Expand.render hv sys.nonneg he (Flow.solved C idx).rounded p ht
      let q := visits u l + C.result z (Rendering.site p) w.walks
      let ys := shortcut r r (euler vs r q)
      Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l +
        (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) ∧
      (euler vs r q).length ≤ tourBudget (Fintype.card V) ∧
      traceCalls vs (fuel q) r q ≤ 2 * tourBudget (Fintype.card V) + 1 := by
  intro C z p w
  have hz := (Flow.solved C idx).rounded
  have hb := (Flow.solved C idx).bound
  have hw := Expand.render_bound hv sys.nonneg he hz p ht F hx (k := 3) (by simpa using hσ)
  obtain ⟨walk,hcost⟩ := seeded_walk hv r sys hs hz (w.supported hz) (w.bill hz)
    (fun M hm he => hl M (w.observe F hz he) hm)
  let q := visits u l + (D.program (Path.toll Y) a).result z (Rendering.site p) w.walks
  have hlen : (euler vs r q).length ≤ tourBudget (Fintype.card V) := by
    rw [← Nat.cast_le (α := ℚ),walk.length_eq,seeded_mass,tourBudget,Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr len) hw
  refine ⟨(walk.shortcut_spec c).1,(walk.shortcut_spec c).2.trans
    (hcost.trans (add_le_add le_rfl (hb.trans_eq (D.cost _ _)))),hlen,?_⟩
  rw [traceCalls_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlen) 1

end ATSP.Runtime.Placement
