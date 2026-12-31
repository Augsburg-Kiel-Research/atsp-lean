/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerProgram
public import ATSP.Runtime.PlacementExecute

/-!
# Traversing the actual placement computed from a scaled ledger

The origin and destination list of each wire are read from the same
placement and gate decoder as in `Placement.tour`. The bound on multiplicity
follows from the box on the original LP and the selected scale.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.EulerStack
open Scaled Deletion Network Placement Finset Attachment Cslib.Algorithms.Lean.TSP

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n m : ℕ} {x : Amount V}
    {B : Finset V} {Y : Prices.Shore B → ℚ} {σ τ : ℚ}
    {f : Fin n → Node x Y} {D : Ledger x (fun i => (f i).zone) σ τ}
    {a : Fin n → Tariff V} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {es : List D.E} {C : Circuit (Vertex D) (Arc D)}
    {A : Type} [DecidableEq A] {ids : List (Arc D)}

def tourInput (name : V ↪ A) (hc : C = D.program (Path.toll Y) a)
    (idx : Vertex D ⊕ Arc D ≃ Fin m) (full : ∀ e, e ∈ es)
    (ids : List (Arc D)) (vs : List V) (edge : V → V → ℚ) (r u : V) (l : List V) : Input A :=
  let z := solution C idx full
  let p := place hc (solution_spec (C := C) idx full).rounded r full
  encode name vs r r u l ids z (fun i => site p (C.edge i).1)
    (walks D (Expand.gateWalk vs edge p a))

private theorem expanded (full : ∀ e, e ∈ es) {z : Arc D → ℚ}
    (p : D.Placement z) (gates : Key V n → List V) :
    Placement.expand full C z p gates = C.result z (site p) (walks D gates) := by
  have he := Subsingleton.elim (enumeration full) (inferInstance : Fintype (Arc D))
  unfold Placement.expand
  rw [he]
  rfl

theorem tour_eq (name : V ↪ A) (hc : C = D.program (Path.toll Y) a)
    (idx : Vertex D ⊕ Arc D ≃ Fin m) (full : ∀ e, e ∈ es) (hv : ∀ i, i ∈ vs)
    (nd : ids.Nodup) (all : ∀ i, i ∈ ids) (edge : V → V → ℚ) (r u : V) (l : List V)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3) :
    execute (tourInput name hc idx full ids vs edge r u l) =
      (Placement.tour hc idx full vs edge r u l).map name := by
  have hz := (solution_spec (C := C) idx full).rounded
  have hz' : (D.program (Path.toll Y) a).Rounding (solution C idx full) := by
    rw [← hc]
    exact hz
  unfold tourInput Placement.tour Placement.produce Placement.decode
  dsimp only
  rw [expanded]
  refine execute_eq name r r u l _ hv nd all hz.integral ?_
  exact fun i _ => multiplicity_bound D hx (k := 3) (by simpa using hσ) hz' i

theorem tour_spec (name : V ↪ A) (hc : C = D.program (Path.toll Y) a)
    (idx : Vertex D ⊕ Arc D ≃ Fin m) (full : ∀ e, e ∈ es)
    (hv : ∀ i, i ∈ vs) (nd : ids.Nodup) (all : ∀ i, i ∈ ids) (r : V)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (len : l.length ≤ 3 * Fintype.card V)
    (F : Control f (u :: l).toFinset)
    (hx : ∀ e, x e ≤ (Capacity.cap (Fintype.card V) : ℚ)) (hσ : σ ≤ 3)
    (ht : ∀ i, Expand.Direct (a i) (D.p i) (f i))
    {edge : V → V → ℚ} (he : edge = Path.toll Y)
    (hl : ∀ M, Observation F D M → Uniform M (u :: l).toFinset → Uniform M univ) :
    let ys := Placement.tour hc idx full vs edge r u l
    execute (tourInput name hc idx full ids vs edge r u l) = ys.map name ∧
    Hamiltonian r r ys ∧
    walkCost c.cost r ys r ≤ charge c.cost u l +
      (σ * price (Path.toll Y) x + ∑ i, (a i).total (D.p i) σ) := by
  obtain ⟨ham,cost,_⟩ := Placement.tour_spec hc idx full hv r sys hs len F hx hσ ht he hl
  exact ⟨tour_eq name hc idx full hv nd all edge r u l hx hσ,ham,cost⟩

end ATSP.Runtime.EulerStack
