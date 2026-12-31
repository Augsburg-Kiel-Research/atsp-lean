/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeReplay

/-! # The computed plan retains precisely the replayable decisions -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Retain
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour
open ATSP.Prices.Compact (Point prices)

variable {m : ℕ} {S : Finset (Fin m)} {r : Fin m}
    {L : List (Fin m)} {c : DirectedMetric (Fin m)} {E : BoxLP.Enumeration}
    {gen : Pivot.Generator (Fin m)} {full : ∀ i, i ∈ L}

def generated (gen : Pivot.Generator (Fin m)) (r : Fin m) (L : List (Fin m))
    (full : ∀ i, i ∈ L) (a : Initial.Output (Fin m)) : Invariant a.1 (prices a.2 {r}) :=
  faithful r L L.dedup (fun i => List.mem_dedup.mpr (full i)) a.1 a.2 {r}
    (Decision.source gen L.dedup a.1 a.2 {r}) (Decision.source gen L.dedup (rev a.1) a.2 {r})

def Plan.Good (t : Plan gen E r L full c S) : Prop :=
  ∀ i, generated gen r L full t.a (t.saved i).entry

attribute [local irreducible] Decision.source Pivot.generate rule

theorem fromInitial_good (hg : Pivot.Adequate gen) (E : BoxLP.Enumeration) (r : Fin m)
    (full : ∀ i, i ∈ L) (c : DirectedMetric (Fin m)) (hs : S.Nonempty)
    (a : Initial.Output (Fin m)) (eq : Initial.run E {r} 0 c = some a) :
    (fromInitial hg E r full c hs a eq).Good := by
  unfold Plan.Good fromInitial
  extract_lets spec pick t
  have hp : Preserved (generated gen r L full a) pick :=
    rule_faithful r full (fun i => List.mem_dedup.mpr (full i)) (List.nodup_dedup L)
      spec.1.sys spec.2.1 (Decision.source_spec Table.Replay.all_excluded hg _ _ _ _)
      (Decision.source_spec Table.Replay.all_excluded hg _ _ _ _)
  have hh : AllSaved (generated gen r L full a) t :=
    saved_of_execute (Reach.active_spec a.2 {r}).2 (BoxLP.correct E) spec.1.sys
      spec.2.1 full pick _ hp S hs _ (SplitLP.ready (BoxLP.correct E) spec.2.1 spec.1.sys S)
      (fun _ _ => true) (Fintype.card (Fin m)) (Nat.le_add_right _ _)
  intro i
  dsimp only [id]
  refine push (generated gen r L full a) rfl rfl ?_ (hh i)
  simp only [true_and]

theorem compute_good (hg : Pivot.Adequate gen) (E : BoxLP.Enumeration) (r : Fin m)
    (full : ∀ i, i ∈ L) (c : DirectedMetric (Fin m)) (hs : S.Nonempty) :
    (compute hg E r full c hs).Good :=
  fromInitial_good hg E r full c hs _ _

theorem tourPlan_good (E : BoxLP.Enumeration) (r : Fin m) (full : ∀ i, i ∈ L)
    (c : DirectedMetric (Fin m)) (hs : S.Nonempty) :
    (tourPlan E r full c hs).Good :=
  compute_good (Pivot.adequate (BoxLP.correct E)) E r full c hs

end ATSP.Runtime.Retain
