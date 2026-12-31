/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SolveTour
public import ATSP.Reduction.FromTour
public import ATSP.Reduction.Polynomial

/-! # The prescribed-path algorithm using the ordered tour computation

Restrict the original enumeration to each requested subinstance. The
reduction uses the same LP ordering convention throughout. The final
bound counts the reduction's operations with each tour request counted
once. It does not account for the work inside the tour solver.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime
open Finset Reduction

variable {V : Type} [DecidableEq V] {n : ℕ} {s t : V} {ε : ℚ} {L : List V}

def restrictOrder (L : List V) (U : Finset V) : List U :=
  L.filterMap fun v => if h : v ∈ U then some ⟨v,h⟩ else none

theorem restrict_full (full : ∀ i, i ∈ L) (U : Finset V) (v : U) : v ∈ restrictOrder L U :=
  List.mem_filterMap.mpr ⟨v.val,full _,by simp [v.property]⟩

def solveParts (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L) (c : DirectedMetric V) :
    Solver V :=
  fun U r => solveTour E (restrict_full full U) (onPart c U) r

theorem solveParts_spec (E : BoxLP.Enumeration) (full : ∀ i, i ∈ L) (c : DirectedMetric V) :
    SubtourLP c tourFactor (solveParts E full c) :=
  fun U r => solveTour_spec E (restrict_full full U) (onPart c U) r

variable [Fintype V] {v : Fin n → V}

def solvePath (E : BoxLP.Enumeration) (hv : Function.Surjective v)
    (c : DirectedMetric V) (s t : V) (ε : ℚ) : List V :=
  algorithm c (solveParts E (fun i => List.mem_ofFn.mpr (hv i)) c) tourFactor ε s t v

theorem solvePath_spec (E : BoxLP.Enumeration) (hv : Function.Surjective v)
    (c : DirectedMetric V) (hs : s ≠ t) (he : 0 < ε) :
    Guarantee c s t (5664071/1000000+ε) (solvePath E hv c s t ε) :=
  algorithm_of_lp hs tourFactor_ge he (solveParts_spec E _ c) hv

def numberedPath (c : DirectedMetric (Fin n)) (s t : Fin n) (ε : ℚ) :=
  solvePath BoxLP.standard Function.surjective_id c s t ε

theorem numberedPath_spec {s t : Fin n} (c : DirectedMetric (Fin n))
    (hs : s ≠ t) (he : 0 < ε) :
    Guarantee c s t (5664071/1000000+ε) (numberedPath c s t ε) :=
  solvePath_spec BoxLP.standard Function.surjective_id c hs he

theorem reduction_work (he : 0 < ε) :
    ∃ k : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V] {n : ℕ} {v : Fin n → V}
      (E : BoxLP.Enumeration) (hv : Function.Surjective v) (c : DirectedMetric V) (s t : V),
      s ≠ t →
      let sub := solveParts E (fun i => List.mem_ofFn.mpr (hv i)) c
      let out := execution c sub tourFactor ε s t v
      Guarantee c s t (tourFactor+ε) out.1 ∧ out.2 ≤ (Fintype.card V+2)^k := by
  obtain ⟨k,hk⟩ := polynomial_execution.{0} tourFactor ε tourFactor_ge he
  refine ⟨k,?_⟩
  intro V _ _ n v E hv c s t hs
  exact hk c _ s t v hs (solveParts_spec E (fun i => List.mem_ofFn.mpr (hv i)) c) hv

end ATSP.Runtime
