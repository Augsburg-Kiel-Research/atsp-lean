/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PlacementRun
public import ATSP.Runtime.Produce

/-! # Constructing the tour of a compiled scaled ledger

The ordinary wire enumeration supplies the finite instance for the
cost solver and both endpoint scans. Gate walks are constructed by the
direct tariff decoder, and the same vertex list drives the final traversal.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Placement
open Scaled Deletion Network Finset Attachment Cslib.Algorithms.Lean.TSP

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n m : ℕ} {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin n → Tariff V} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {es : List D.E} {C : Circuit (Vertex D) (Arc D)}

def decode (hc : C = D.program (Path.toll Y) a) (full : ∀ e, e ∈ es)
    (vs : List V) (edge : V → V → ℚ) (r u : V) (l : List V)
    (z : Arc D → ℚ) (hz : C.Rounding z) : Amount V :=
  let p := place hc hz r full
  visits u l + expand full C z p (Expand.gateWalk vs edge p a)

/-- The input circuit is supplied explicitly. Its relation to the ledger
is a proof, independent of any strip selection used to build the circuit. -/
def produce (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (vs : List V) (edge : V → V → ℚ) (r u : V) (l : List V) :=
  decode hc full vs edge r u l (solution C idx full) (solution_spec idx full).rounded

def tour (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (vs : List V) (edge : V → V → ℚ) (r u : V) (l : List V) :=
  shortcut r r (euler vs r (produce hc idx full vs edge r u l))

private theorem agree {α β : Type*} {P : α → Prop} (g : ∀ i, P i → β)
    {i j : α} (e : i = j) (hi : P i) (hj : P j) : g i hi = g j hj := by
  cases e
  rfl

theorem tour_spec (hc : C = D.program (Path.toll Y) a) (idx : Vertex D ⊕ Arc D ≃ Fin m)
    (full : ∀ e, e ∈ es) (hv : ∀ i, i ∈ vs) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    (F : Control f (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3)
    (ht : ∀ i, Expand.Direct (a i) (D.p i) (f i))
    {edge : V → V → ℚ} (he : edge = Path.toll Y)
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ) :
    let q := produce hc idx full vs edge r u l
    let ys := tour hc idx full vs edge r u l
    Hamiltonian r r ys ∧
    walkCost c.cost r ys r ≤ charge c.cost u l +
      (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) ∧
    (euler vs r q).length ≤ tourBudget (Fintype.card V) ∧
    traceCalls vs (fuel q) r q ≤ 2 * tourBudget (Fintype.card V) + 1 := by
  subst C
  let C := D.program (Path.toll Y) a
  let hz := Flow.solved C idx
  let p := place (D := D) (a := a) (d := Path.toll Y) rfl hz.rounded r full
  let w := Expand.render hv sys.nonneg he hz.rounded p ht
  have eq : produce (C := C) (a := a) rfl idx full vs edge r u l =
      visits u l + C.result (Flow.solve C idx) (Rendering.site p) w.walks := by
    refine (agree (decode (C := C) (a := a) rfl full vs edge r u l) (solution_eq idx full)
      (solution_spec idx full).rounded hz.rounded).trans ?_
    exact congrArg (visits u l + ·) (expand_eq (C := C) full w)
  dsimp only [tour]
  rw [eq]
  exact explicit_tour idx full hv r sys hs len F hx hσ ht he hl

end ATSP.Runtime.Placement
