/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeTicketList

/-! # Common inputs of the ticket calculations and their record layout -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact


abbrev Either (A B : Type) := Option A × Option B
def eitherCode {I J A B : Type} (a : I → A) (b : J → B) : I ⊕ J → Either A B
  | .inl i => (some (a i),none)
  | .inr j => (none,some (b j))

theorem either_inj {I J A B : Type} {a : I → A} {b : J → B}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (eitherCode a b) := by
  rintro (i|j) (i'|j') <;> simp [eitherCode,ha.eq_iff,hb.eq_iff]

abbrev PlaceID (A : Type) := Either A (ℕ × Bool)
abbrev ArcRecord (A B : Type) := B × A × A × Bool × ℚ × ℚ
abbrev TicketRecord (A : Type) := ArcRecord (PlaceID A) TicketID × ℕ × List ℕ

structure Packet (A : Type) where
  n : ℕ
  s : Fin n
  t : Fin n
  x : Amount (Fin n)
  p : Point (Fin n)
  D : Finset (Fin n)
  c : DirectedMetric (Fin n)
  feas : PathFeasible s t x
  rep : Representatives x D
  H : System (terminals s t) (arcCost c) x (prices p {s,t}) p.π
  P : ReturnPlan feas D
  σ : ℚ
  hl : 2 ≤ σ
  hu : σ ≤ 3
  station : Station (Fin n) → A

namespace Packet
variable {A : Type} (z : Packet A)
abbrev L := List.finRange z.n
abbrev full := (finOrder z.n).full
abbrev C := Return.chain z.full z.rep z.feas
abbrev T := Return.table z.full z.H
abbrev d := Return.metrics z.full z.x z.H.nonneg
abbrev X := Crossing z.feas z.D
abbrev M := Rooted.Coupling z.C
abbrev J := Rooted.Ticket z.C
abbrev crossings := Return.crossings z.L z.feas z.D
abbrev couplings := Return.couplings z.L z.C
abbrev tickets := Return.tickets z.L z.C
abbrev members := Return.members z.L z.D
abbrev ends := Return.ends z.L z.D
abbrev endCode (a : z.D × Bool) := (a.1.val.val,a.2)
abbrev addr := eitherCode z.station z.endCode
abbrev route (j : z.J) : Return.Record (Fin z.n) :=
  ((Return.endpoints z.C z.P j).1,Return.leg z.C z.P z.L (Sparse.edge z.p {z.s,z.t}) j)
def entry (j : z.J) : ArcRecord (PlaceID A) TicketID :=
  (ticketCode j,z.addr (ticket z.C j).1,z.addr (ticket z.C j).2,force z.C j,
    Return.flow z.C z.P z.σ j,Return.fee z.C z.P z.T z.d z.full j)
def info (j : z.J) : TicketRecord A := (z.entry j,partCode (z.route j))
end Packet

structure Available {Ω : Type} {R A : Type} [Code R] [Code A] (e : Ω → R) (z : Ω → Packet A) :
    Prop where
  core : Core e (fun t => (z t).x) (fun t => (z t).p) (fun t => (z t).s) (fun t => (z t).t)
  roots : HasVertices e (fun t => (z t).D)
  ready : Ready e (fun t => (z t).P)
  scale : Runs e (fun t => (z t).σ)
  station : Query e (I := fun t => Station (Fin (z t).n)) (fun _ => stationCode)
    (fun t => (z t).station)

variable {Ω : Type} {R A : Type} [Code R] [Code A] {e : Ω → R} {z : Ω → Packet A}

theorem Available.base (h : Available e z) {Γ S : Type} [Code S] {g : Γ → S}
    (p : Γ → Ω) (he : Runs g (fun y => e (p y))) : Available g (fun y => z (p y)) :=
  ⟨h.core.base p he,h.roots.base (p := p) he,h.ready.base p he,
    h.scale.base (p := p) he,h.station.base p he⟩

end ATSP.Runtime.ReturnTime
