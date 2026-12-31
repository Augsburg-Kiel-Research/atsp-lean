/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.LevelPrices
public import ATSP.Runtime.MetricRuns

/-! # From the metric input to the whole sparse price system -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Pricing
open ATSP.Machine Prices BoxLP Turing.MultiTapeTM

/-- This type indexes the correctness proof. The actual input is only the metric
and the two terminals, with equal terminals for the tour relaxation. -/
structure Case where
  n : ℕ
  c : DirectedMetric (Fin n)
  s : Fin n
  t : Fin n
  a : Initial.Output (Fin n)
  result : Initial.run standard {s,t} (terminals s t) c = some a

def Case.data (z : Case) := Flat.flat z.c z.s z.t

def Case.input (z : Case) : Metric := ⟨z.n,(z.s,z.t),z.c⟩

def book {n : ℕ} (a : Initial.Output (Fin n)) (s t : Fin n) :=
  (tables a,ledger a.2 {s,t})

theorem tables_time : Runs Case.data (fun z => tables z.a) :=
  ⟨both,both_time,fun z => both_eq z.c z.s z.t z.result⟩

theorem book_time : Runs Case.data (fun z => book z.a z.s z.t) := by
  have v := Runs.input Case.data
  have hv : HasHeights Case.data (fun z => z.a.2) :=
    HasHeights.of_columns v.fst.fst tables_time.snd
  have h : HasVertices Case.data (fun z => {z.s,z.t}) := by
    have h₀ : HasVertices Case.data (fun _ => ∅) :=
      HasSet.empty (a := fun z : Case => vertex z.n)
    have h₁ := h₀.insert (i := fun z => z.t) v.fst.snd.snd
    exact h₁.insert (i := fun z => z.s) v.fst.snd.fst
  exact tables_time.pair (hv.list h)

theorem binary_book : MetricTape.Binary (fun z : Case => MetricTape.input z.c z.s z.t)
    (fun z => code (book z.a z.s z.t)) :=
  MetricTape.binary_of_runs (z := Case.input) Flat.flat_time book_time
    (ComputableInPolyTime.id' (encIn := code))

/-- All values and shores used by the deletion procedure, with no advice
and with one fixed machine even as the vertex count changes. -/
theorem binary_prices :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n),
        ∃ a : Initial.Output (Fin n),
          Initial.run standard {s,t} (terminals s t) c = some a ∧
          Initial.Valid {s,t} (terminals s t) c a ∧ Flat.feasible s t a.1 ∧
          (∀ y, Flat.feasible s t y → price c.cost a.1 ≤ price c.cost y) ∧
          (ledger a.2 {s,t}).length ≤ n^2 ∧
          (∀ D : Shore {s,t}, Prices.Compact.prices a.2 {s,t} D ≠ 0 →
            (pack (vertex n) D.val,Prices.Compact.prices a.2 {s,t} D) ∈ ledger a.2 {s,t}) ∧
          let input := MetricTape.input c s t
          M.ComputesInTimeAndSpace input (code (book a s t))
            (ct * (input.length+1)^dt) (cs * (input.length+1)^ds) := by
  obtain ⟨q,ct,dt,cs,ds,S,hS,M,hM⟩ := binary_book
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro n c s t
  obtain ⟨a,ha,hv,hf,ho,_⟩ := Flat.optimum c s t
  exact ⟨a,ha,hv,hf,ho,ledger_length _ _,ledger_complete _,hM ⟨n,c,s,t,a,ha⟩⟩

end ATSP.Runtime.Pricing
