/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompileSource
public import ATSP.Runtime.CompileTime

/-! # Witness lengths for the packet and gate rows

The packet bound uses consecutive cut coordinates. At a gate the amount
is a scaled sum over the arrival ports only. Both estimates hold for
every gate pairing produced by the ordered compiler.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Network Placement Prices.Compact
open ATSP.Runtime.Compact (Bits)
open ATSP.Prices.Compact.TariffLP (product_bits)

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n k h d m r s t : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} {p : Point V} {a : Fin n → Tariff V}
    (vs : List V) (full : ∀ i, i ∈ vs) (D : Ledger x T σ τ) (B : Finset V)

/-- Bounds for the primal data, scale and local plan entries. -/
structure PlanBits (D : Ledger x T σ τ) (r s t : ℕ) : Prop where
  primal : ∀ e, Bits (x e) r
  scale : Bits σ s
  arrive : ∀ i q g, Bits ((D.p i).arrive q g) t
  depart : ∀ i q g, Bits ((D.p i).depart q g) t

def massWidth (v r s t : ℕ) :=
  let w := Strips.Tiles.width (Dimensions.kinds v) t r
  (s + (w+w+1)) + (s + (t+1) * Dimensions.ports v)

theorem load_bits (hp : PlanBits D r s t) (k : Key V n) :
    Bits (D.load k) (s + (t+1) * Dimensions.ports (Fintype.card V)) := by
  apply product_bits hp.scale
  have hh := Bits.sum Finset.univ (fun q => (D.p k.1).arrive q k.2)
    (fun q => hp.arrive k.1 q k.2)
  rw [Finset.card_univ,show Fintype.card (Local.Port V) = Dimensions.ports (Fintype.card V)
    by simp [Local.Port,Dimensions.ports,Fintype.card_prod]] at hh
  exact hh

theorem mass_bits (p : Point V) (a : Fin n → Tariff V) (hp : PlanBits D r s t)
    (e : Arc (ordered vs full D)) :
    Bits ((circuit vs full D p B a).mass e) (massWidth (Fintype.card V) r s t) := by
  rw [circuit_sparse]
  cases e with
  | inl e =>
    exact (Ordered.line_bits vs full D hp.primal hp.scale hp.arrive hp.depart e.1).mono
      (Nat.le_add_right _ _)
  | inr g => exact (load_bits D hp g).mono (Nat.le_add_left _ _)

def storage (v m k d h r s t : ℕ) :=
  sourceBound (Dimensions.vertices v) (Dimensions.arcs v) (width v m k d h)
    (massWidth v r s t)

/-- Every indexing of the materialized rows satisfies the same storage
bound, including the fractional mass in the last two fields of each row. -/
theorem storage_bound {l f : ℕ} (i : Vertex (ordered vs full D) ≃ Fin l)
    (j : Arc (ordered vs full D) ≃ Fin f) (hn : n ≤ Fintype.card V)
    (hx : ∀ e, x e ≤ (m : ℚ)) (hs : σ ≤ (k : ℚ))
    (hp : ∀ z v, Bits (p.height z v) d) (ha : TariffBits a h) (hd : PlanBits D r s t) :
    Flow.sourceLength (circuit vs full D p B a) i j ≤
      storage (Fintype.card V) m k d h r s t := by
  refine (stored_length i j (circuit_bits vs full D B hx hs hp ha)
    (mass_bits vs full D B p a hd)).trans ?_
  have hi := Dimensions.sites (ordered vs full D) hn
  change Fintype.card (Vertex (ordered vs full D)) ≤ _ at hi
  rw [Fintype.card_congr i,Fintype.card_fin] at hi
  have hj := arcs_le vs full D hn
  rw [Fintype.card_congr j,Fintype.card_fin] at hj
  unfold storage sourceBound
  gcongr

end ATSP.Runtime.Compile
