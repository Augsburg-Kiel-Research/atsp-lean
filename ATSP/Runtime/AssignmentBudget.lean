/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentBits
public import ATSP.Runtime.AssignmentTour

/-! # Assignment solver calls in the logarithmic tour

For each level, decode the solver's actual answer and identify its
permutation with the cycle cover used to build the tour. Sum the
instruction counts over the trace. The budget counts the flow programs
only, excluding preparation of the instances and tour traversal.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Assignment
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.Encoding Cslib.WordRAM

variable {n : ℕ} {o : BoxLP.Order (Fin n)} {c : DirectedMetric (Fin n)}

/-- The two natural numbers are the word width and instruction count. -/
def Executed (L : ℕ) (q : Round (selector o c)) (bt : ℕ × ℕ) : Prop :=
  let C := active c q.active q.big
  let p := index (o.restrict q.active)
  let I := Flow.instanceOf C p
  let z := Flow.restore C p I.answerWords
  bt.1 ≤ wordLimit L L ∧
  (encCostFlowInstance I).length ≤ inputLimit L L ∧
  (encList encNat I.answerWords).length ≤ outputLimit L L ∧
  ExecutesList bt.1 program (.init I.encode) I.answerWords bt.2 ∧
  ∃ hz : Flow.Optimal C z, permutation (o.restrict q.active) hz = q.cover

theorem single_run (r : Fin n) (q : Round (selector o c)) :
    let L := (MetricTape.tour c r).length
    ∃ bt : ℕ × ℕ, Executed L q bt ∧ bt.2 ≤ stepLimit L L := by
  obtain ⟨hi,ho,b,hb,t,ht,run,eq,_⟩ := active_bounds o c r q.active q.big
  refine ⟨(b,t),⟨hb,hi,ho,run,?_⟩,ht⟩
  rw [eq]
  exact ⟨Flow.solved _ _,q.chosen.symm⟩

theorem batch_runs (r : Fin n) (qs : List (Round (selector o c))) :
    let L := (MetricTape.tour c r).length
    ∃ ts : List (ℕ × ℕ), List.Forall₂ (Executed L) qs ts ∧
      (ts.map Prod.snd).sum ≤ qs.length * stepLimit L L := by
  intro L
  induction qs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons q qs ih =>
    obtain ⟨ts,hs,hle⟩ := ih
    obtain ⟨bt,hr,hb⟩ := single_run r q
    refine ⟨bt::ts,.cons hr hs,?_⟩
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add hle hb

/-- The selected covers, the output vertex list, and one machine run
for each selected cover with a common polynomial instruction budget. -/
theorem logarithmic_runs {vs : List (Fin n)} (full : ∀ i, i ∈ vs)
    (c : DirectedMetric (Fin n)) (r : Fin n) :
    let L := (MetricTape.tour c r).length
    let o := BoxLP.Order.ofList vs full
    let k := Nat.log 2 (Fintype.card (Fin n))
    let qs := rounds o.rank (selector o c) k Finset.univ
    logarithmicTour full c r =
      shortcut r r (Network.euler o.items r ((qs.map (fun q => Cover.arcs q.cover)).sum)) ∧
    ∃ ts : List (ℕ × ℕ), List.Forall₂ (Executed L) qs ts ∧
      (ts.map Prod.snd).sum ≤ L * stepLimit L L := by
  intro L o k qs
  obtain ⟨len,_,eq⟩ := logarithmicTour_trace full c r
  obtain ⟨ts,run,hs⟩ := batch_runs r qs
  refine ⟨eq,ts,run,hs.trans (Nat.mul_le_mul_right _ (len.trans ?_))⟩
  exact (Nat.log_le_self _ _).trans ((Fintype.card_fin n).trans_le (MetricTape.size c r r))

end ATSP.Runtime.Assignment
