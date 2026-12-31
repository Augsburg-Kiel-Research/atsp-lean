/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SolvePath
public import ATSP.Runtime.FiniteTour
public import ATSP.Runtime.MetricTape

/-! # The finite tour and prescribed path routines with one binary interface

The input carries the number of vertices. For a tour the root occupies
both endpoint fields. With distinct endpoints use the path reduction
at the fixed rational accuracy. A one-vertex tour has no internal vertices.
-/

set_option synthInstance.maxSize 16384
@[expose] public section
namespace ATSP.Runtime.MetricTape

abbrev Instance := (n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)

def compute (ε : ℚ) (z : Instance) : List (Fin z.1) :=
  if z.2.1.1 = z.2.1.2 then
    if 2 ≤ z.1 then finiteTour z.2.2 z.2.1.1 else numberedTour z.2.2 z.2.1.1
  else numberedPath z.2.2 z.2.1.1 z.2.1.2 ε

def result (ε : ℚ) (z : Instance) : List ℕ := (compute ε z).map Fin.val

def factor (n : ℕ) := if 2 ≤ n then Cover.coefficient n else 5664071/1000000

variable {n : ℕ} (c : DirectedMetric (Fin n)) {s t : Fin n} {ε : ℚ}

theorem diagonal (r : Fin n) (ε : ℚ) :
    Cover.Guarantee c r (compute ε ⟨n,(r,r),c⟩) (factor n) := by
  by_cases hn : 2 ≤ n
  · simpa only [compute,ite_true,hn,factor] using finiteTour_spec c r hn
  · simpa only [compute,ite_true,hn,ite_false,factor] using numberedTour_spec c r

theorem distinct (hs : s ≠ t) (he : 0 < ε) :
    Reduction.Guarantee c s t (5664071/1000000+ε) (compute ε ⟨n,(s,t),c⟩) := by
  simpa only [compute,hs,ite_false] using numberedPath_spec c hs he

theorem output_le (he : 0 < ε) (z : Instance) :
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat (result ε z)).length ≤
      (encInstance z).length := by
  rcases z with ⟨k,⟨a,b⟩,d⟩
  by_cases h : a = b
  · subst b
    exact answer_le_input d (diagonal d a ε).1
  · exact answer_le_input d (distinct d h he).1

end ATSP.Runtime.MetricTape
