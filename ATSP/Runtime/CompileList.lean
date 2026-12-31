/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Compile

/-! # A compiler whose only vertex enumeration is the supplied list

The input contains the local arrival and departure plans. It does not
require a preselected partition, an ambient finite instance on the
vertices, or a numbering of the resulting wires.
-/

set_option synthInstance.maxSize 2048
@[expose] public section
namespace ATSP.Runtime.Compile
open Scaled Network Prices.Compact

universe u
variable {V : Type u} [DecidableEq V] {n : ℕ}

@[instance_reducible] def vertices (vs : List V) (full : ∀ i, i ∈ vs) : Fintype V :=
  ⟨vs.toFinset,fun i => List.mem_toFinset.mpr (full i)⟩

structure Input (vs : List V) (full : ∀ i, i ∈ vs) (x : Amount V)
    (T : Fin n → Finset V) (σ τ : ℚ) where
  feasible : letI := vertices vs full; TourFeasible x
  pos : 0 < σ
  unit : σ * τ = 1
  φ : Fin n → Amount V
  split : ∀ i e, 0 ≤ φ i e ∧ φ i e ≤ x e
  plans : letI := vertices vs full; ∀ i, Local.Plan (Local.capacity x (φ i) (T i)) τ

namespace Input
variable {vs : List V} {full : ∀ i, i ∈ vs} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} (I : Input vs full x T σ τ)
    (p : Point V) (B : Finset V) (a : Fin n → Tariff V)

def ledger :=
  letI := vertices vs full
  Ordered.fromPlans (T := T) vs full I.feasible I.pos I.unit I.φ I.split I.plans

def build :=
  letI := vertices vs full
  circuit vs full I.ledger p B a

theorem build_eq :
    letI := vertices vs full
    I.build p B a = I.ledger.program (Path.toll (prices p B)) a := by
  let := vertices vs full
  exact circuit_eq vs full I.ledger p B a

def records :=
  letI := vertices vs full
  rows vs full I.ledger p B a

theorem records_length (hn : n ≤ vs.dedup.length) :
    (I.records p B a).length ≤ Dimensions.arcs vs.dedup.length := by
  let := vertices vs full
  have he : vs.dedup.length = Fintype.card V :=
    Strips.count (fun i => List.mem_dedup.mpr (full i)) (List.nodup_dedup vs)
  rw [he] at hn ⊢
  exact rows_length vs full I.ledger p B a hn

end Input
end ATSP.Runtime.Compile
