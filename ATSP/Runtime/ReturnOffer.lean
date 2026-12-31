/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateFactory
public import ATSP.Runtime.OfferSolve

/-! # Exact local feasibility on the subdivided vertices -/

set_option synthInstance.maxSize 8192
@[expose] public section
namespace ATSP.Runtime.Return

variable {V : Type} [DecidableEq V] [Fintype V] {vs : List V}

def localSolver (full : ∀ i, i ∈ vs) : Gate.Oracle (Option V) :=
  letI : BoxLP.Order V := BoxLP.Order.ofList vs full
  ⟨OfferLP.solve BoxLP.standard,OfferLP.accepts BoxLP.standard,OfferLP.present BoxLP.standard⟩

end ATSP.Runtime.Return
