/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerContactTime
public import ATSP.Runtime.PlacementLedger

/-! # The gate records produced by scanning an actual ledger -/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.EulerStack
open Scaled Deletion Network Placement

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} {D : Ledger x T σ τ}
    {d : V → V → ℚ} {a : Fin n → Tariff V}
    {C : Circuit (Vertex D) (Arc D)} {z : Arc D → ℚ}
    {A J : Type} {es : List D.E}

def gateInput (name : V ↪ A) (key : Key V n ↪ J)
    (C : Circuit (Vertex D) (Arc D)) (z : Arc D → ℚ) (r : V) (es : List D.E)
    (ks : List (Key V n)) : Incidences J A :=
  (name r,ks.map key,
    incidence name key (fun e => unsplit (C.edge (.inl e)).2) (z ∘ Sum.inl) (right D) es,
    incidence name key (fun e => unsplit (C.edge (.inl e)).1) (z ∘ Sum.inl) (left D) es)

theorem gate_locations [DecidableEq J] (name : V ↪ A) (key : Key V n ↪ J)
    (hc : C = D.program d a) (hz : C.Rounding z) (r : V) (full : ∀ i, i ∈ es)
    (ks : List (Key V n)) :
    locateAll (gateInput name key C z r es ks) =
      ks.map fun g => (key g,name ((place hc hz r full).start g),
        name ((place hc hz r full).stop g)) :=
  contacts_eq name key (fun e => unsplit (C.edge (.inl e)).2)
    (fun e => unsplit (C.edge (.inl e)).1) (z ∘ Sum.inl) (right D) (left D) r es ks

end ATSP.Runtime.EulerStack
