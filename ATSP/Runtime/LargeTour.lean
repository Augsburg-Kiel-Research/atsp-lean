/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Refinement
public import ATSP.Runtime.SeedRoutes
public import ATSP.Runtime.SeedSearch

/-! # The finite-size tour algorithm on numbered instances

For the finite-size improvement only pairs
and triples from a polynomial list of interval routes are needed.
The saving test uses the same prices as the subsequent rounding.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime
open Finset Cover

variable {V : Type} [DecidableEq V] [Fintype V] {L : List V}

section
variable [BoxLP.Order V]

def initialTour (E : BoxLP.Enumeration) (c : DirectedMetric V) (r : V) :
    {a : Initial.Output V // Initial.run E {r} 0 c = some a} := by
  have present : (Initial.run E {r} 0 c).isSome := by
    obtain ⟨_,eq,_⟩ := Initial.tour E c r
    rw [eq]
    rfl
  exact ⟨_,(Option.some_get present).symm⟩

def largeTour (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L) (c : DirectedMetric V) (r : V) :=
  let a := initialTour E c r
  let M := SeedRoutes.routes a.val.1 a.val.2 {r} L
  let w := SeedSearch.select a.val.1 a.val.2 {r} c M r
  Retain.withSeed E full c r a.val a.property w.1 w.2

theorem largeTour_spec (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L) (c : DirectedMetric V)
    (r : V) (hn : 64 ≤ Fintype.card V) :
    Guarantee c r (largeTour E full c r) (coefficient (Fintype.card V)) := by
  let a := initialTour E c r
  obtain ⟨z,hz,hv,hx,_⟩ := Initial.tour E c r
  have eq : z = a.val := Option.some.inj (hz.symm.trans a.property)
  subst z
  have h := SeedSearch.select_spec r hx hv.sys (by omega) (SeedRoutes.paths full hx hv.sys)
  exact Retain.withSeed_spec E full c r a.val a.property _ _ hn h.1 h.2.1 h.2.2

end

end ATSP.Runtime
