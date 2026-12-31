/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Plan
public import ATSP.Runtime.DecisionGenerator
public import ATSP.Certificate.Tour.Replay.All

/-! # Running the adaptive plan with the computed walk selector

For a fixed pivot generator, the initial LPs, deletion blocks, split
LPs, and both walk orientations require no additional choice of routine.
The bound on the width of the adjusted flows is unchanged.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Process
open Finset Deletion Local ATSP.Certificate.Tour
open ATSP.Prices.Compact (prices)
open ATSP.Runtime.Compact (Bits)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {S : Finset V}
    {L : List V} {k : ℕ} {gen : Pivot.Generator V}

def generatedRoutine (gen : Pivot.Generator V) (r : V) (L : List V)
    (full : ∀ i, i ∈ L) : Routine V :=
  fun a => Decision.special gen r L.dedup (fun i => List.mem_dedup.mpr (full i)) a.1 a.2 {r}

theorem generatedRoutine_spec (hg : Pivot.Adequate gen) (E : BoxLP.Enumeration) (r : V)
    (full : ∀ i, i ∈ L) (c : DirectedMetric V) (a : Initial.Output V)
    (he : Initial.run E {r} 0 c = some a) :
    Special a.1 (prices a.2 {r}) (generatedRoutine gen r L full a) := by
  obtain ⟨u,hu,valid,hx,_⟩ := Initial.tour E c r
  have eq : a = u := Option.some.inj (he.symm.trans hu)
  subst a
  exact Decision.special_spec Table.Replay.all_excluded hg r
    (fun i => List.mem_dedup.mpr (full i)) (List.nodup_dedup L) valid.sys hx

def generatedPlan (gen : Pivot.Generator V) (E : BoxLP.Enumeration) (r : V)
    (L : List V) (full : ∀ i, i ∈ L) (c : DirectedMetric V) (S : Finset V) :=
  plan E r L c S (generatedRoutine gen r L full)

theorem generatedPlan_spec (hg : Pivot.Adequate gen) (E : BoxLP.Enumeration) (r : V)
    (full : ∀ i, i ∈ L) (c : DirectedMetric V) (hc : ∀ i j, Bits (c.cost i j) k)
    (hs : S.Nonempty) :
    ∃ (a : Initial.Output V) (n : ℕ) (f : Fin n → Node a.1 (prices a.2 {r})) (F : Control f S),
      generatedPlan gen E r L full c S = some (a,records F) ∧ Initial.Valid {r} 0 c a ∧
      (∀ y, TourFeasible y → price c.cost a.1 ≤ price c.cost y) ∧
      n + S.card ≤ Fintype.card V ∧
      let G := Optimize.adjusted (BoxLP.solver E) (BoxLP.correct E) F
      Stable G ∧ (∀ i, Chosen (f i) (G.lower i) (Clear G i)) ∧
      ∀ i e, Bits (G.lower i e) (afterLength (Fintype.card V)
        (Initial.primalLength (Fintype.card V) k)) :=
  plan_spec E r full c hc hs (generatedRoutine gen r L full) (generatedRoutine_spec hg E r full c)

end ATSP.Runtime.Process
