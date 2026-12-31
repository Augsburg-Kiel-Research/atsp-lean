/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateFactory
public import ATSP.Runtime.OfferSolve
public import ATSP.Runtime.OrderedWinner

/-! # The general tour algorithm with prescribed LP orders

The numbered routine derives all row and column orders from the vertex order.
After the two initial LPs, the procedure builds the common schedule,
selects one trial, solves its local feasibility problems and rounds
the resulting network. The tour routine needs no supplied LP points,
special walks, local plans or rounded circuits.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1400000
@[expose] public section
namespace ATSP.Runtime
open Finset Prices

variable {V : Type} [DecidableEq V] [Fintype V] {S : Finset V} {r : V}
    {L : List V} {c : DirectedMetric V} {E : BoxLP.Enumeration}
    {gen : Pivot.Generator V} {full : ∀ i, i ∈ L}

section
variable [BoxLP.Order V]

def Gate.solver (E : BoxLP.Enumeration) : Gate.Oracle V :=
  ⟨OfferLP.solve E,OfferLP.accepts E,OfferLP.present E⟩

def Retain.Plan.maker (t : Retain.Plan gen E r L full c S) : t.Maker where
  forward := Gate.factory (Gate.solver E) full (Sparse.edge_eq t.a.2 {r}) t.valid.sys
    t.forward_rates
  backward := Gate.factory (Gate.solver E) full (Sparse.edge_eq t.a.2 {r})
    (Local.reverse_system t.valid.sys t.G.feasible)
    t.backward_rates

end

def solveTour (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L) (c : DirectedMetric V) (r : V) :
    List V :=
  letI : BoxLP.Order V := ⟨L.dedup,List.nodup_dedup L,fun i => List.mem_dedup.mpr (full i)⟩
  let t := Retain.tourPlan E r full c (singleton_nonempty r)
  t.tour t.maker

theorem solveTour_spec (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L)
    (c : DirectedMetric V) (r : V) :
    Cover.Guarantee c r (solveTour E full c r) (5664071/1000000) := by
  let _ : BoxLP.Order V := ⟨L.dedup,List.nodup_dedup L,fun i => List.mem_dedup.mpr (full i)⟩
  let t := Retain.tourPlan E r full c (singleton_nonempty r)
  exact t.guarantee t.maker

def numberedTour {n : ℕ} (c : DirectedMetric (Fin n)) (r : Fin n) :=
  solveTour BoxLP.standard (fun i => List.mem_finRange i) c r

theorem numberedTour_spec {n : ℕ}
    (c : DirectedMetric (Fin n)) (r : Fin n) :
    Cover.Guarantee c r (numberedTour c r) (5664071/1000000) :=
  solveTour_spec BoxLP.standard _ c r

end ATSP.Runtime
