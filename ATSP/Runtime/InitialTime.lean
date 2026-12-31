/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TariffTime
public import ATSP.Runtime.FlatMachine

/-! # Both LP answers from one binary metric

Store arc loads in row-major order. For the pricing solution we store all
height, crossing and potential coordinates, in precisely the column order
of the optimization problem. This suffices for arbitrary later lookups.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1800000
@[expose] public section
namespace ATSP.Runtime.Pricing
open ATSP.Machine Prices BoxLP Turing.MultiTapeTM
open Prices.Compact (Point)
open Prices.Compact.TariffLP (encode unpack encode_unpack)

abbrev Tables := List ℚ × List ℚ

def both (a : Flat.Instance) : Tables :=
  let x := Flat.solve a
  (x,(Tape.maximize (build (a,x))).2)

theorem both_time : ComputableInPolyTime both Flat.instanceEnc code := by
  have a := Runs.input (fun z : Flat.Instance => z)
  have x := a.call Flat.solve_time
  exact (x.pair (((a.pair x).call build_time).call Tape.maximize_time).snd).realize

variable {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n)

def columns (p : Point (Fin n)) := (colOrder n).items.map (encode p)

def tables (a : Initial.Output (Fin n)) : Tables := (Flat.vector a.1,columns a.2)

theorem both_eq {a : Initial.Output (Fin n)}
    (ha : Initial.run standard {s,t} (terminals s t) c = some a) :
    both (Flat.flat c s t) = tables a := by
  simp only [both,Flat.solve_initial c s t ha,maximize_eq]
  cases hz : Initial.primal standard {s,t} (terminals s t) c with
  | none => simp [Initial.run,hz] at ha
  | some z =>
    let x := Compact.project z
    cases hw : Optimize.tariff (solver standard) {s,t} (terminals s t)
        (arcCost c) x (Optimize.width (terminals s t)) (Optimize.width (arcCost c))
        (Optimize.width x) with
    | none =>
      unfold x at hw
      simp [Initial.run,hz,Optimize.pricePoint,hw] at ha
    | some w =>
      unfold x at hw
      simp [Initial.run,hz,Optimize.pricePoint,hw] at ha
      subst a
      simp only [hw,Tape.response,tables,columns,encode_unpack]

abbrev Metric := (n : ℕ) × (Fin n × Fin n) × DirectedMetric (Fin n)

def compute (z : Metric) := both (Flat.flat z.2.2 z.2.1.1 z.2.1.2)

theorem compute_time : ComputableInPolyTime compute MetricTape.encInstance code :=
  both_time.comp Flat.flat_time

theorem binary_initial :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n),
        ∃ a : Initial.Output (Fin n),
          Initial.run standard {s,t} (terminals s t) c = some a ∧
          Initial.Valid {s,t} (terminals s t) c a ∧ Flat.feasible s t a.1 ∧
          (∀ y, Flat.feasible s t y → price c.cost a.1 ≤ price c.cost y) ∧
          let input := MetricTape.input c s t
          M.ComputesInTimeAndSpace input (code (tables a))
            (ct * (input.length+1)^dt) (cs * (input.length+1)^ds) := by
  obtain ⟨time,space,ht,hs,q,S,hS,M,hM⟩ := compute_time.exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro n c s t
  obtain ⟨a,ha,hv,hf,ho,_⟩ := Flat.optimum c s t
  have hw := hM ⟨n,(s,t),c⟩
  rw [show compute ⟨n,(s,t),c⟩ = tables a from both_eq c s t ha] at hw
  exact ⟨a,ha,hv,hf,ho,hw.1,hw.2.1.mono (hct _),hw.2.2.mono (hcs _)⟩

end ATSP.Runtime.Pricing
