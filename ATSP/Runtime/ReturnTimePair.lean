/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRegions
public import ATSP.Runtime.PriceMachine

/-! # A binary multitape machine for the two interval paths of Lemma 13

The input contains just the directed metric and endpoints. The output
also includes the common optimal flow, the compact price coordinates,
and the sparse ledger so later computations may reuse them.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Path BoxLP Pricing Turing.MultiTapeTM

def report {n : ℕ} (a : Initial.Output (Fin n)) (s t : Fin n) (l : Fin 2 → List (Fin n)) :=
  (book a s t,(l 0).map Fin.val,(l 1).map Fin.val)

def output (z : Case) := report z.a z.s z.t
  (PathPack.paths (finOrder z.n) z.a.1 z.s z.t z.a.2)

theorem output_time : Runs Case.data output := by
  have v := Runs.input Case.data
  have hx : Reach.HasGraph Case.data (fun z => z.a.1) :=
    v.fst.fst.pair tables_time.fst
  have hp : HasHeights Case.data (fun z => z.a.2) :=
    HasHeights.of_columns v.fst.fst tables_time.snd
  have hw := paths_time (s := Case.s) (t := Case.t) hx hp v.fst.snd.fst v.fst.snd.snd
  exact book_time.pair (Runs.pair (hw 0) (hw 1))

theorem on_data {A : Type} [Code A] {f : Case → A} (h : Runs Case.data f) :
    MetricTape.Binary (fun z : Case => MetricTape.input z.c z.s z.t) (fun z => code (f z)) :=
  MetricTape.binary_of_runs (z := Case.input) (g := f) Flat.flat_time h
    (ComputableInPolyTime.id' (encIn := code))

theorem binary_output : MetricTape.Binary (fun z : Case => MetricTape.input z.c z.s z.t)
    (fun z => code (output z)) := on_data output_time

theorem binary_pair :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n), s ≠ t →
        ∃ (a : Initial.Output (Fin n)) (l : Fin 2 → List (Fin n)),
          PathPack.run c s t = some (a,l) ∧ PathFeasible s t a.1 ∧
          (∀ y, PathFeasible s t y → price c.cost a.1 ≤ price c.cost y) ∧
          Pair a.1 (Prices.Compact.prices a.2 {s,t}) l ∧
          let input := MetricTape.input c s t
          M.ComputesInTimeAndSpace input (code (report a s t l))
            (ct * (input.length+1)^dt) (cs * (input.length+1)^ds) := by
  obtain ⟨q,ct,dt,cs,ds,S,hS,M,hM⟩ := binary_output
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro n c s t hst
  obtain ⟨a,ha,hv,hx,hmin⟩ := Initial.path standard c hst
  obtain ⟨_,avoid⟩ := PathPack.avoiding hst ha
  exact ⟨a,PathPack.paths (finOrder n) a.1 s t a.2,by simp [PathPack.run,ha]; rfl,
    hx,hmin,PathPack.paths_spec _ hx hv.sys avoid,hM ⟨n,c,s,t,a,ha⟩⟩

end ATSP.Runtime.ReturnTime
