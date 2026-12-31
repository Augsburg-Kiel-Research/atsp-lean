/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeWiringIndex
public import ATSP.Runtime.ReturnTimeTicketBounds

/-! # The spliced input and output of the return solver -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

namespace Wiring

abbrev LabelID (B : Type) := Either B TicketID

def internal {A B : Type} (r : ArcRecord A B) : ArcRecord (PlaceID A) (LabelID B) :=
  ((some r.1,none),(some r.2.1,none),(some r.2.2.1,none),r.2.2.2)

def external {A B : Type} (r : TicketRecord A) : ArcRecord (PlaceID A) (LabelID B) :=
  ((none,some r.1.1),r.1.2)

structure Scene (A B : Type) where
  q : Packet A
  U : Type
  E : Type
  [du : DecidableEq U]
  [de : DecidableEq E]
  [fu : Fintype U]
  [fe : Fintype E]
  G : RegionGraph U E q.feas q.σ
  a : U ↪ A
  b : E ↪ B
  station : ∀ i, q.station i = a (G.station i)
  vs : List U
  es : List E
  nodes : ∀ i, i ∈ vs
  arcs : ∀ i, i ∈ es
  bound : ∀ i, G.mass i ≤ (EulerStack.limit q.n : ℚ)
  regional : (E → ℚ) → E → Return.Record (Fin q.n)

attribute [instance] Scene.du Scene.de Scene.fu Scene.fe

namespace Scene
variable {A B : Type} (z : Scene A B)

abbrev V := z.U ⊕ z.q.D × Bool
abbrev J := z.E ⊕ z.q.J
abbrev vertices := Return.either z.vs z.q.ends
abbrev labels := Return.either z.es z.q.tickets
abbrev fullV := Return.either_full z.nodes (Return.ends_full z.q.full z.q.D)
abbrev fullJ := Return.either_full z.arcs (Return.tickets_full z.q.full z.q.C)
abbrev idxV := Return.numbered z.fullV
abbrev idxJ := Return.numbered z.fullJ
abbrev vert : z.V → PlaceID A := eitherCode z.a z.q.endCode
abbrev label : z.J → LabelID B := eitherCode z.b ticketCode
abbrev C := Return.circuit z.q.C z.q.P z.q.T z.q.d z.G z.q.rep z.q.hl z.q.full
abbrev solution := Return.solution z.q.C z.q.P z.q.T z.q.d z.G z.q.rep z.q.hl z.q.full
  z.nodes z.arcs
abbrev output := Return.output z.q.C z.q.P z.q.T z.q.d z.G z.q.rep z.q.hl z.q.full
  z.nodes z.arcs z.regional
abbrev d := FlowTape.data z.C z.idxV z.idxJ

theorem vert_inj : Function.Injective z.vert :=
  either_inj z.a.injective (by rintro ⟨i,b⟩ ⟨j,d⟩; simp [Packet.endCode,Fin.val_inj])
theorem label_inj : Function.Injective z.label :=
  either_inj z.b.injective ticketCode_inj

def region (i : z.E) : ArcRecord A B :=
  (z.b i,z.a (z.G.edge i).1,z.a (z.G.edge i).2,z.G.fixed i,z.G.mass i,z.G.cost i)

def fixed : z.J → Bool := Sum.elim z.G.fixed (force z.q.C)
def record (i : z.J) : ArcRecord (PlaceID A) (LabelID B) :=
  (z.label i,z.vert (z.C.edge i).1,z.vert (z.C.edge i).2,z.fixed i,z.C.mass i,z.C.toll i)

theorem bring (p : Place z.q.D) : z.q.addr p = z.vert (z.G.bring p) := by
  cases p with
  | inl a => exact congrArg (fun x => (some x,none)) (z.station a)
  | inr j => rfl

theorem record_left (i : z.E) : internal (z.region i) = z.record (.inl i) := rfl
theorem record_right (i : z.q.J) : external (z.q.info i) = z.record (.inr i) := by
  simp only [external,Packet.info,Packet.entry,z.bring]
  rfl

theorem bounded (i : z.J) : z.C.mass i ≤ (EulerStack.limit z.q.n : ℚ) := by
  cases i with
  | inl j => exact z.bound j
  | inr a => exact z.q.flow_bound a

theorem solution_eq :
    Flow.solve z.C (Flow.numbering z.idxV z.idxJ) = z.solution := by
  unfold solution Return.solution
  dsimp only
  rw [Return.solution_cast]
  exact solve z.C z.fullV z.fullJ

theorem value_eq (i : z.J) : FlowTape.value z.d (z.idxJ i).val = z.solution i :=
  (FlowTape.value_eq z.C z.idxV z.idxJ i).trans (congrFun z.solution_eq i)

end Scene

structure Visible {Ω : Type} {R A B : Type} [Code R] [Code A] [Code B] (e : Ω → R)
    (z : Ω → Scene A B) : Prop where
  available : Available e (fun t => (z t).q)
  nodes : Scan e (fun t => (z t).vs) (fun t => (z t).a)
  arcs : Scan e (fun t => (z t).es) (fun t => (z t).region)

end Wiring

end ATSP.Runtime.ReturnTime
