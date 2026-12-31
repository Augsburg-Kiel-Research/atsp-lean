/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompileEncode
public import ATSP.Runtime.OrderedTour

/-! # Agreement with the tour built from the ordered ledger

The ordinary plan runner may read the program lazily or use a
materialized table. It receives identical solver data and produces
identical vertex sequences in the two cases.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Deletion Network Placement Prices.Compact

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}
    (vs : List V) (full : ∀ i, i ∈ vs) (p : Point V) (B : Finset V)
    (D : Ledger x T σ τ) (a : Fin n → Tariff V)

theorem matrix_eq :
    matrix vs full D B p a = Ordered.compile vs full D (Sparse.edge p B) a := by
  rw [matrix,circuit_sparse]
  rfl

theorem solve_eq :
    Flow.solve (circuit vs full D p B a) (Ordered.index vs full D) =
      Flow.solve ((ordered vs full D).program (Sparse.edge p B) a) (Ordered.index vs full D) := by
  rw [circuit_sparse]

section

variable {p B} {f : Fin n → Node x (prices p B)}
    (L : Ledger x (fun i => (f i).zone) σ τ)

def tour (r u : V) (l : List V) :=
  Placement.tour (D := ordered vs full L) (a := a) (circuit_eq vs full L p B a)
    (Ordered.index vs full L) (Ordered.wires_full vs full L) vs (Sparse.edge p B) r u l

theorem tour_eq (r u : V) (l : List V) :
    tour vs full a L r u l = Ordered.tour vs full L a (Sparse.edge_eq p B) r u l := by
  unfold tour
  simp only [circuit_sparse,Ordered.tour]

end
end ATSP.Runtime.Compile
