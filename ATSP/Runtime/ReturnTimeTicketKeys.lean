/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeProfile
public import ATSP.Runtime.ReturnRun
public import ATSP.Runtime.EulerOpen
public import ATSP.Runtime.EulerOutput
public import ATSP.Runtime.AssignmentTimeFlow

/-! # Encodings for return stations, ports, tickets and walk records -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path ATSP.Path.Rooted BoxLP Pricing Prices Prices.Compact

abbrev StationCode := (Option ℕ × Option ℕ) × Bool
abbrev PlaceCode := Option StationCode × Option (ℕ × Bool)
abbrev Cross := ℕ × Port
abbrev TicketID := ℕ × Cross × Port

def stationCode {n : ℕ} (a : Station (Fin n)) : StationCode :=
  ((a.1.1.map Fin.val,a.1.2.map Fin.val),a.2)

def partCode {n : ℕ} (a : Return.Record (Fin n)) := (a.1.val,a.2.map Fin.val)

section
variable {n : ℕ} {s t : Fin n} {x : Amount (Fin n)} {D : Finset (Fin n)}
    {feas : PathFeasible s t x} {C : Chain feas D}

def placeCode : Place D → PlaceCode
  | .inl a => (some (stationCode a),none)
  | .inr p => (none,some (p.1.val.val,p.2))

def crossCode (a : Crossing feas D) : Cross := (a.1.val.val,port a.2.val)

def coupleCode (a : Coupling C) := (crossCode a.1,port a.2.val)

def ticketCode : Ticket C → TicketID
  | .inl none => (0,default,default)
  | .inl (some a) => (1,crossCode a,default)
  | .inr (.inl a) => (2,crossCode a,default)
  | .inr (.inr (.inl a)) => (3,crossCode a,default)
  | .inr (.inr (.inr (.inl v))) => (4,(v.val.val,default),default)
  | .inr (.inr (.inr (.inr a))) => (5,coupleCode a)

theorem crossCode_inj : Function.Injective (crossCode (feas := feas) (D := D)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  obtain ⟨h,h'⟩ := Prod.mk.inj he
  have eq : i = j := Subtype.ext (Fin.ext h)
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (port_inj _ h'))

theorem coupleCode_inj : Function.Injective (coupleCode (C := C)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  obtain ⟨h,h'⟩ := Prod.mk.inj he
  have eq : i = j := crossCode_inj h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (port_inj _ h'))

theorem ticketCode_inj : Function.Injective (ticketCode (C := C)) := by
  rintro ((_|a)|a|a|v|a) ((_ | b)|b|b|w|b) <;>
    simp [ticketCode,crossCode_inj.eq_iff,coupleCode_inj.eq_iff,Fin.val_inj]
end

end ATSP.Runtime.ReturnTime
