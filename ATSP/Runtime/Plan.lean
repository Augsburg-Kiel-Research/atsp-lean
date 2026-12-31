/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.RecordSize
public import ATSP.Runtime.Walk
public import ATSP.Runtime.BoxSizeInitial
public import ATSP.Local.Preserve

/-! # From the metric to the adaptive deletion records

The special walk routine is an explicit input. No solver or choice of
primal, prices, blocks, ordinary walks or regional splits is required
from it. The batch of subtree corrections leaves all chosen walks valid.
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

abbrev Routine (V : Type) := Initial.Output V → Picker V

def plan (E : BoxLP.Enumeration) (r : V) (L : List V) (c : DirectedMetric V)
    (S : Finset V) (choose : Routine V) : Option (Initial.Output V × List (Record V)) := do
  let a ← Initial.run E {r} 0 c
  let A := Reach.active a.2 {r}
  let walk := pick r L a.1 a.2 {r} (choose a)
  return (a,run (BoxLP.solver E) L a.1 A walk S)

theorem plan_spec (E : BoxLP.Enumeration) (r : V) (full : ∀ v, v ∈ L) (c : DirectedMetric V)
    (hc : ∀ i j, Bits (c.cost i j) k) (hs : S.Nonempty) (choose : Routine V)
    (special : ∀ a, Initial.run E {r} 0 c = some a → Special a.1 (prices a.2 {r}) (choose a)) :
    ∃ (a : Initial.Output V) (n : ℕ) (f : Fin n → Node a.1 (prices a.2 {r})) (F : Control f S),
      plan E r L c S choose = some (a, records F) ∧ Initial.Valid {r} 0 c a ∧
      (∀ y, TourFeasible y → price c.cost a.1 ≤ price c.cost y) ∧
      n + S.card ≤ Fintype.card V ∧
      let G := Optimize.adjusted (BoxLP.solver E) (BoxLP.correct E) F
      Stable G ∧ (∀ i, Chosen (f i) (G.lower i) (Clear G i)) ∧
      ∀ i e, Bits (G.lower i e) (afterLength (Fintype.card V)
        (Initial.primalLength (Fintype.card V) k)) := by
  obtain ⟨a,he,ha,hx,ho⟩ := Initial.tour E c r
  have hw := (Initial.run_bits E (fun _ => Bits.zero _) hc he).1
  obtain ⟨n,f,F,hr,chosen,len⟩ := run_spec (Reach.active_spec a.2 {r}).2
    (BoxLP.correct E) ha.sys hx full (pick_spec r full ha.sys (special a he)) hs
  obtain ⟨_,stable,eq,hb⟩ := Optimize.adjusted_spec (BoxLP.correct E) F
  refine ⟨a,n,f,F,?_,ha,ho,len,stable,fun i => (chosen i).replace (eq i) (hb i),
    after_bits E hw hr⟩
  simp [plan,he,hr]

end ATSP.Runtime.Process
