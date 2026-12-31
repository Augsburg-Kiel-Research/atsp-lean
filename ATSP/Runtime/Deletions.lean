/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Generate
public import ATSP.Runtime.DecisionPlan

/-! # Computing the stable deletion schedule from a directed metric

Each matrix order may be fixed in advance. Every special walk is chosen
by the same finite search. In particular there is no hypothesis on a
caller's ability to find a walk meeting the local inequality.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Process
open Finset Deletion Local
open ATSP.Prices.Compact (prices)
open ATSP.Runtime.Compact (Bits)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {S : Finset V}
    {L : List V} {k : ℕ}

def deletions (E : BoxLP.Enumeration) (r : V) (L : List V) (full : ∀ i, i ∈ L)
    (c : DirectedMetric V) (S : Finset V) :=
  generatedPlan (Pivot.generate (BoxLP.solver E)) E r L full c S

theorem deletions_spec (E : BoxLP.Enumeration) (r : V)
    (full : ∀ i, i ∈ L) (c : DirectedMetric V) (hc : ∀ i j, Bits (c.cost i j) k)
    (hs : S.Nonempty) :
    ∃ (a : Initial.Output V) (n : ℕ) (f : Fin n → Node a.1 (prices a.2 {r})) (F : Control f S),
      deletions E r L full c S = some (a,records F) ∧ Initial.Valid {r} 0 c a ∧
      (∀ y, TourFeasible y → price c.cost a.1 ≤ price c.cost y) ∧
      n + S.card ≤ Fintype.card V ∧
      let G := Optimize.adjusted (BoxLP.solver E) (BoxLP.correct E) F
      Stable G ∧ (∀ i, Chosen (f i) (G.lower i) (Clear G i)) ∧
      ∀ i e, Bits (G.lower i e) (afterLength (Fintype.card V)
        (Initial.primalLength (Fintype.card V) k)) :=
  generatedPlan_spec (Pivot.adequate (BoxLP.correct E)) E r full c hc hs

end ATSP.Runtime.Process
