/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.RetainRun
public import ATSP.Runtime.RetainPrice
public import ATSP.Runtime.DecisionPlan

/-! # Computing the plan, signed choices and local price formulas

The certificate for each adjusted node refers to the same signed trial
as the original split. In particular no search or choice of local data
appears in the program that turns an adjusted node into an affine price.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime.Retain
open Finset Prices Deletion Rank Local ATSP.Certificate.Tour
open ATSP.Prices.Compact (prices)
open ATSP.Runtime.Compact (Bits)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {S : Finset V} {r : V}
    {L : List V} {c : DirectedMetric V} {E : BoxLP.Enumeration} {k : ℕ}
    {gen : Pivot.Generator V} {full : ∀ i, i ∈ L}

def generate (gen : Pivot.Generator V) (r : V) (L : List V) (full : ∀ i, i ∈ L)
    (a : Initial.Output V) : Picker V :=
  let K := L.dedup
  dispatch r L K (fun i => List.mem_dedup.mpr (full i)) a.1 a.2 {r}
    (Decision.source gen K a.1 a.2 {r}) (Decision.source gen K (rev a.1) a.2 {r})

omit [BoxLP.Order V] in
theorem erase_eq (gen : Pivot.Generator V) (r : V) (full : ∀ i, i ∈ L)
    (a : Initial.Output V) :
    erase (generate gen r L full a) =
      Process.pick r L a.1 a.2 {r} (Process.generatedRoutine gen r L full a) :=
  dispatch_eq _ _ _ _ _ _ _ _

structure Plan (gen : Pivot.Generator V) (E : BoxLP.Enumeration) (r : V)
    (L : List V) (full : ∀ i, i ∈ L) (c : DirectedMetric V) (S : Finset V) where
  a : Initial.Output V
  initial : Initial.run E {r} 0 c = some a
  valid : Initial.Valid {r} 0 c a
  optimal : ∀ y, TourFeasible y → price c.cost a.1 ≤ price c.cost y
  n : ℕ
  f : Fin n → Node a.1 (prices a.2 {r})
  F : Control f S
  saved : ∀ i, Checked (generate gen r L full a) (f i) (F.lower i) (Clear F i)
  trace : Process.run (BoxLP.solver E) L a.1 (Reach.active a.2 {r})
    (erase (generate gen r L full a)) S = Process.records F

def fromInitial (hg : Pivot.Adequate gen) (E : BoxLP.Enumeration) (r : V)
    (full : ∀ i, i ∈ L) (c : DirectedMetric V) (hs : S.Nonempty)
    (a : Initial.Output V) (eq : Initial.run E {r} 0 c = some a) :
    Plan gen E r L full c S := by
  have spec : Initial.Valid {r} 0 c a ∧ TourFeasible a.1 ∧
      ∀ y, TourFeasible y → price c.cost a.1 ≤ price c.cost y := by
    obtain ⟨u,hu,h⟩ := Initial.tour E c r
    rw [show a = u from Option.some.inj (eq.symm.trans hu)]
    exact h
  let pick : Rule a.1 (prices a.2 {r}) (generate gen r L full a) :=
    rule r full (fun i => List.mem_dedup.mpr (full i)) (List.nodup_dedup L)
      spec.1.sys spec.2.1 (Decision.source_spec Table.Replay.all_excluded hg _ _ _ _)
      (Decision.source_spec Table.Replay.all_excluded hg _ _ _ _)
  let t := run (Reach.active_spec a.2 {r}).2 (BoxLP.correct E) spec.1.sys spec.2.1 full pick hs
  refine ⟨a,eq,spec.1,spec.2.2,t.n,t.f,t.F,fun i => ?_,t.trace⟩
  simpa only [true_and] using t.saved i

def compute (hg : Pivot.Adequate gen) (E : BoxLP.Enumeration) (r : V)
    (full : ∀ i, i ∈ L) (c : DirectedMetric V) (hs : S.Nonempty) :
    Plan gen E r L full c S := by
  have present : (Initial.run E {r} 0 c).isSome := by
    obtain ⟨_,eq,_⟩ := Initial.tour E c r
    rw [eq]
    rfl
  let a := (Initial.run E {r} 0 c).get present
  have eq : Initial.run E {r} 0 c = some a := (Option.some_get present).symm
  exact fromInitial hg E r full c hs a eq

namespace Plan
variable (t : Plan gen E r L full c S)

theorem projection :
    Process.generatedPlan gen E r L full c S = some (t.a,Process.records t.F) := by
  have he := t.trace
  rw [erase_eq] at he
  simp [Process.generatedPlan,Process.plan,t.initial,he]

def G := Optimize.adjusted (BoxLP.solver E) (BoxLP.correct E) t.F

theorem stable : Stable t.G := (Optimize.adjusted_spec (BoxLP.correct E) t.F).2.1

theorem size : t.n + S.card ≤ Fintype.card V := t.F.schedule.size

theorem width (hc : ∀ i j, Bits (c.cost i j) k) (i : Fin t.n) (e : V × V) :
    Bits (t.G.lower i e) (Process.afterLength (Fintype.card V)
      (Initial.primalLength (Fintype.card V) k)) :=
  Process.after_bits E (Initial.run_bits E (fun _ => Bits.zero _) hc t.initial).1 t.trace i e

def entry (i : Fin t.n) : Entry (t.f i) (t.G.lower i) (Clear t.G i) :=
  adjusted (BoxLP.correct E) t.F i (t.saved i).entry

theorem chosen (i : Fin t.n) : Chosen (t.f i) (t.G.lower i) (Clear t.G i) :=
  (t.entry i).chosen

theorem retained (i : Fin t.n) : (t.entry i).tag = (t.saved i).entry.tag :=
  adjusted_tag (BoxLP.correct E) (t.saved i).entry

theorem exact_call (i : Fin t.n) (b : Bool) (hb : Clear t.G i ↔ b = true) :
    generate gen r L full t.a (t.f i).prior (t.f i).zone (t.F.lower i) b =
      (((t.f i).i,(t.f i).j,(t.f i).l),(t.entry i).tag) := by
  rw [t.retained i]
  exact (t.saved i).exact_call b (((Optimize.adjusted_spec (BoxLP.correct E) t.F).2.2.1 i).trans hb)

def fees (i : Fin t.n) : Lines := lines t.G i (t.entry i)

theorem fees_spec (i : Fin t.n) : Priced t.G i (t.fees i) :=
  priced t.G i (t.entry i)

end Plan

end ATSP.Runtime.Retain
