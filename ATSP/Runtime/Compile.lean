/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompileRows
public import ATSP.Runtime.OrderedIndex
public import ATSP.Runtime.Sparse
import Mathlib.Data.List.Nodup

/-! # Compiling the ordered ledger with compact physical prices

Every ordinary wire is evaluated once in packet order, then every
gate in stage order. Only the compact pool of priced shores is used
for the physical toll, including when a shore contains many vertices.
-/

set_option synthInstance.maxSize 2048
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Network Placement Prices.Compact

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

variable (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ)

/-- All wire labels followed by all gate labels, including unused ones. -/
def labels : List (Arc (ordered vs full D)) :=
  (Ordered.wires vs full D).map Sum.inl ++
    (List.finRange n ×ˢ Strips.order vs).map Sum.inr

theorem labels_full (e : Arc (ordered vs full D)) : e ∈ labels vs full D := by
  cases e with
  | inl i =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,Ordered.wires_full vs full D i,rfl⟩)
  | inr g =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨g,List.mem_product.mpr
      ⟨List.mem_finRange _,Strips.order_full full _⟩,rfl⟩)

theorem labels_nodup : (labels vs full D).Nodup := by
  refine List.nodup_append.mpr ⟨(Ordered.wires_nodup vs full D).map Sum.inl_injective,
    ((List.nodup_finRange _).product (Strips.order_nodup _)).map Sum.inr_injective,?_⟩
  intro e h e' h' he
  subst e'
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨g,_,hg⟩ := List.mem_map.mp h'
  cases hg

theorem labels_length (hn : n ≤ Fintype.card V) :
    (labels vs full D).length ≤ Dimensions.arcs (Fintype.card V) := by
  rw [labels,List.length_append,List.length_map,List.length_map,List.length_product,
    List.length_finRange,Strips.order_length full]
  exact Nat.add_le_add (Ordered.wires_length vs full D hn) (Nat.mul_le_mul_right _ hn)

variable (p : Point V) (B : Finset V) (a : Fin n → Tariff V)

def rows := table ((ordered vs full D).program (Sparse.edge p B) a) (labels vs full D)

def circuit : Circuit (Vertex (ordered vs full D)) (Arc (ordered vs full D)) :=
  materialize ((ordered vs full D).program (Sparse.edge p B) a) (labels_full vs full D)

theorem rows_length (hn : n ≤ Fintype.card V) :
    (rows vs full D p B a).length ≤ Dimensions.arcs (Fintype.card V) :=
  (table_length _ _).trans_le (labels_length vs full D hn)

theorem circuit_sparse :
    circuit vs full D p B a = (ordered vs full D).program (Sparse.edge p B) a :=
  materialize_eq _ _

theorem circuit_eq :
    circuit vs full D p B a = (ordered vs full D).program (Path.toll (prices p B)) a := by
  rw [circuit_sparse,Sparse.edge_eq]

end ATSP.Runtime.Compile
