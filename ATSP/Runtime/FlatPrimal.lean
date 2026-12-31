/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatBuild
public import ATSP.Runtime.FlatEq
public import ATSP.Runtime.FlatInputModes

/-! # The initial primal solution from the encoded metric

The original arc variables form the first square block of the optimizer's
answer. The other coordinates are the slack and commodity variables.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1800000
@[expose] public section
namespace ATSP.Runtime.Flat
open BoxLP Prices Turing.MultiTapeTM ComputableInPolyTime

def solve (a : Instance) : List ℚ :=
  (Tape.maximize (build a)).2.take (a.1.1 * a.1.1)

theorem solve_time : ComputableInPolyTime solve instanceEnc (encList encRat) := by
  have x := id' (encIn := instanceEnc)
  have n := x.fst'.fst'
  have r := Tape.keepPrimal_time.comp ((unary_mul' n n).prod (Tape.maximize_time.comp build_time))
  unfold Tape.responseEnc at r
  exact r.snd'

def compute (z : (n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)) :=
  solve (flat z.2.2 z.2.1.1 z.2.1.2)

theorem compute_time : ComputableInPolyTime compute MetricTape.encInstance (encList encRat) :=
  solve_time.comp flat_time

variable {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n)

theorem maximize_eq : Tape.maximize (build (flat c s t)) =
    Tape.response (colOrder n) (Initial.primal standard {s,t} (terminals s t) c) := by
  rw [build_eq,Tape.maximize_eq]
  rfl

def vector (x : Amount (Fin n)) := (inferInstance : Order (Fin n × Fin n)).items.map x

theorem solve_eq {z : Compact.Col (Fin n) → ℚ}
    (he : Initial.primal standard {s,t} (terminals s t) c = some z) :
    solve (flat c s t) = vector (Compact.project z) := by
  rw [solve, maximize_eq,he,Tape.response]
  have hh : (vector (Compact.project z)).length = n*n := by
    rw [vector,List.length_map,Order.length,Fintype.card_prod,Fintype.card_fin]
  let rest := (inferInstance : Order
    (Compact.Arc (Fin n) ⊕ (Fin n × Compact.Arc (Fin n)) ⊕
      (Fin n × Compact.Arc (Fin n)) ⊕ (Fin n × Fin n))).items
  have h : (colOrder n).items = (inferInstance : Order (Fin n × Fin n)).items.map
      Compact.arc ++ rest.map Sum.inr := rfl
  change ((colOrder n).items.map z).take (n*n) = _
  rw [h,List.map_append,List.map_map,← hh]
  exact List.take_left

theorem solve_initial {a : Initial.Output (Fin n)}
    (he : Initial.run standard {s,t} (terminals s t) c = some a) :
    solve (flat c s t) = vector a.1 := by
  cases h : Initial.primal standard {s,t} (terminals s t) c with
  | none => simp [Initial.run,h] at he
  | some z =>
    rw [solve_eq c s t h]
    unfold Initial.run at he
    rw [h] at he
    cases hp : Optimize.pricePoint (solver standard) {s,t} (terminals s t) (arcCost c)
        (Compact.project z) <;> simp [hp] at he
    subst a
    rfl

end ATSP.Runtime.Flat
