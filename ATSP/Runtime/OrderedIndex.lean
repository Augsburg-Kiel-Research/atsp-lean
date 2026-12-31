/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Ordered
public import ATSP.Runtime.PlacementLedger
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Numbering the ordered network

Build a duplicate-free wire list for the two incidence scans. For the
circulation solver, combine the finite indices of the vertex, cut and gate
lists by arithmetic on sums and products. No choice of a finite equivalence
is needed.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Ordered
open Network Network.Stages Scaled Placement

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}
    (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ)

/-- Coincident endpoints are shared across all stages and arc ends. -/
def cuts : List (ordered vs full D).positions :=
  (Strips.positions vs D).dedup.attachWith (· ∈ (ordered vs full D).positions)
    (fun _ h => by rw [← positions_eq]; exact List.mem_toFinset.mpr (List.mem_dedup.mp h))

theorem cuts_full (j : (ordered vs full D).positions) : j ∈ cuts vs full D := by
  rw [cuts,List.mem_attachWith,List.mem_dedup,← List.mem_toFinset,positions_eq vs full D]
  exact j.property

theorem cuts_nodup : (cuts vs full D).Nodup :=
  List.nodup_attachWith.mpr (List.nodup_dedup _)

theorem cuts_length (hn : n ≤ Fintype.card V) :
    (cuts vs full D).length ≤ Dimensions.boundaries (Fintype.card V) :=
  ((cuts_nodup vs full D).length_le_card.trans_eq (Fintype.card_coe _)).trans
    (positions_card vs full D hn)

def wires : List (ordered vs full D).E :=
  let L := vs.dedup
  ((L ×ˢ L) ×ˢ cuts vs full D) ×ˢ List.finRange (n+n+1)

theorem wires_full (e : (ordered vs full D).E) : e ∈ wires vs full D :=
  List.mem_product.mpr ⟨List.mem_product.mpr
    ⟨List.mem_product.mpr ⟨List.mem_dedup.mpr (full _),List.mem_dedup.mpr (full _)⟩,
      cuts_full vs full D _⟩,List.mem_finRange _⟩

theorem wires_nodup : (wires vs full D).Nodup := by
  have h := List.nodup_dedup vs
  exact ((h.product h).product (cuts_nodup vs full D)).product (List.nodup_finRange _)

theorem wires_length (hn : n ≤ Fintype.card V) :
    (wires vs full D).length ≤ Dimensions.wires (Fintype.card V) :=
  (wires_nodup vs full D).length_le_card.trans (Dimensions.links _ hn)

section
variable {A B : Type*} {m l : ℕ}

def number [DecidableEq A] (L : List A) (nd : L.Nodup) (all : ∀ a, a ∈ L) :
    A ≃ Fin L.length :=
  (List.Nodup.getEquivOfForallMemList L nd all).symm

def joint (a : A ≃ Fin m) (b : B ≃ Fin l) : A × B ≃ Fin (m*l) :=
  (Equiv.prodCongr a b).trans finProdFinEquiv

def either (a : A ≃ Fin m) (b : B ≃ Fin l) : A ⊕ B ≃ Fin (m+l) :=
  (Equiv.sumCongr a b).trans finSumFinEquiv

end

def size : ℕ :=
  let v := vs.dedup.length
  let packets := v * v * (cuts vs full D).length
  let keys := n * (Strips.order vs).length
  (v + packets * (n+n) + keys * 2) + (packets * (n+n+1) + keys)

/-- Index the split network expected by the cost-scaling solver. -/
def index : Vertex (ordered vs full D) ⊕ Arc (ordered vs full D) ≃ Fin (size vs full D) :=
  let v := number vs.dedup (List.nodup_dedup _) (fun i => List.mem_dedup.mpr (full i))
  let t := number (cuts vs full D) (cuts_nodup vs full D) (cuts_full vs full D)
  let g := number (Strips.order vs) (Strips.order_nodup vs) (Strips.order_full full)
  let b := number [false,true] (by decide) (by intro i; cases i <;> simp)
  let packets := joint (joint v v) t
  let keys := joint (Equiv.refl (Fin n)) g
  let nodes := either (either v (joint packets (Equiv.refl (Fin (n+n))))) (joint keys b)
  let arcs := either (joint packets (Equiv.refl (Fin (n+n+1)))) keys
  either nodes arcs

theorem size_le (hn : n ≤ Fintype.card V) :
    size vs full D ≤ Dimensions.vertices (Fintype.card V) + Dimensions.arcs (Fintype.card V) := by
  have h := Fintype.card_congr (index vs full D)
  rw [Fintype.card_fin,Fintype.card_sum] at h
  rw [← h]
  refine Nat.add_le_add (Dimensions.sites _ hn) ?_
  unfold Arc
  rw [Fintype.card_sum]
  exact Nat.add_le_add (Dimensions.links _ hn) (Dimensions.keys hn)

end ATSP.Runtime.Ordered
