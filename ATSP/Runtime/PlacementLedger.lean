/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Placement
public import ATSP.Runtime.Dimensions
public import ATSP.Scaled.Rendering

/-! # Gate locations read directly from the compiled ledger -/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Placement
open Network Network.Stages Scaled Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ} (D : Ledger x T σ τ)

abbrev Vertex := Place V D.Label (n+n) ⊕ Key V n × Bool
abbrev Arc := D.E ⊕ Key V n

def left (e : D.E) := if e.2 ≤ Layout.center n then e.1.1.1 else e.1.1.2
def right (e : D.E) := if e.2 < Layout.center n then e.1.1.1 else e.1.1.2

variable {D} {d : V → V → ℚ} {a : Fin n → Tariff V}
    {C : Circuit (Vertex D) (Arc D)} {z : Arc D → ℚ} {es : List D.E}

/-- Only the circuit, the flow, a default vertex and the list of ordinary
wires are used. The program equality and feasibility are proof arguments. -/
def place (hc : C = D.program d a) (hz : C.Rounding z) (r : V) (full : ∀ e, e ∈ es) :
    D.Placement z where
  start := locate (fun e => unsplit (C.edge (.inl e)).2) (z ∘ Sum.inl) (right D) r es
  stop := locate (fun e => unsplit (C.edge (.inl e)).1) (z ∘ Sum.inl) (left D) r es
  into i g hi ho := by
    subst C
    exact start_for (A := D.gates) full hz (right D) r hi ho
  fromGate i g hi ho := by
    subst C
    exact stop_for (A := D.gates) full hz (left D) r hi ho

theorem cost_bound (hn : n ≤ Fintype.card V) (nd : es.Nodup) :
    work C z es ≤ Dimensions.gates (Fintype.card V) * (2 * Dimensions.wires (Fintype.card V)) :=
  (work_le C z es).trans (Nat.mul_le_mul (Dimensions.keys hn)
    (Nat.mul_le_mul_left 2 (nd.length_le_card.trans (Dimensions.links D hn))))

end ATSP.Runtime.Placement
