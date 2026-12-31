/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PivotPicker
public import ATSP.Runtime.EulerSeedInitial
public import ATSP.Runtime.GateTimeMaker

/-! # Computing all records of the adaptive deletion plan -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 950000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.PlanTime
open ATSP.Machine Pricing Reach Local GateTape Prices.Compact BoxLP
open Process.Journal (output pick_time PickerTime)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {S : ∀ u, Finset (Fin (n u))} {r : ∀ u, Fin (n u)}
    {c : ∀ u, DirectedMetric (Fin (n u))}
    {t : ∀ u, Retain.Plan (Pivot.generate (solver standard)) standard (r u) (List.finRange (n u))
      (fun i => List.mem_finRange i) (c u) (S u)}

theorem tables_time (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) :
    Runs e (fun u => tables (t u).a) := by
  apply (SeedSearch.pricing_time (r := r) hn hc hr).congr
  intro u
  exact congrArg tables (Option.some.inj
    ((initialTour standard (c u) (r u)).property.symm.trans (t u).initial))

theorem inputs_time (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hr : Runs e (fun u => (r u).val)) :
    HasGraph e (fun u => (t u).a.1) ∧ HasHeights e (fun u => (t u).a.2) := by
  have h := tables_time (t := t) hn hc hr
  exact ⟨hn.pair h.fst,HasHeights.of_columns hn h.snd⟩

private theorem routine {a : ∀ u, Initial.Output (Fin (n u))}
    (hr : Runs e (fun u => (r u).val))
    (hx : HasGraph e (fun u => (a u).1)) (hp : HasHeights e (fun u => (a u).2)) :
    PickerTime e (fun u => Process.generatedRoutine (Pivot.generate (solver standard))
      (r u) (List.finRange (n u)) (fun i => List.mem_finRange i) (a u)) := by
  have h : HasOrder e (fun u => (List.finRange (n u)).dedup) := by
    apply (EulerPaths.fin_order hx.fst).congr
    intro u
    simp only [List.dedup_eq_self.mpr (List.nodup_finRange _)]
  unfold Process.generatedRoutine
  intro Γ D inst z f U V q b hz hu hv hq hb
  exact Decision.special_time (r := r) (L := fun u => (List.finRange (n u)).dedup)
    (fun u i => List.mem_dedup.mpr (List.mem_finRange i)) hr h hx hp (anchor_time (r := r) hr)
    f hz hu hv hq hb

theorem deletion_time (hr : Runs e (fun u => (r u).val)) (hs : HasVertices e S)
    (hx : HasGraph e (fun u => (t u).a.1)) (hp : HasHeights e (fun u => (t u).a.2)) :
    HasRecords e (fun u => (t u).F) := by
  have hb := anchor_time (r := r) hr
  have ho := EulerPaths.fin_order (n := n) hx.fst
  let k := fun u => Process.generatedRoutine (Pivot.generate (solver standard)) (r u)
    (List.finRange (n u)) (fun i => List.mem_finRange i) (t u).a
  have f : PickerTime e k := routine (a := fun u => (t u).a) (r := r) hr hx hp
  have h : PickerTime e (fun u => Process.pick (r u) (List.finRange (n u)) (t u).a.1 (t u).a.2
      {r u} (k u)) := pick_time (r := r) hr ho hx hp hb f
  apply (Process.Journal.run_time (pick := fun u => Process.pick (r u) (List.finRange (n u))
    (t u).a.1 (t u).a.2 {r u} (k u)) hx (active_time hp hb) ho (fun _ i => List.mem_finRange i)
    h hs).congr
  intro u
  have he := (t u).trace
  rw [Retain.erase_eq] at he
  exact congrArg (List.map Process.Journal.output) he

end ATSP.Runtime.PlanTime
