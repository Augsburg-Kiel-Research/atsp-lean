/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatPrimal

/-! # A binary multitape machine for the tour and path relaxations -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1600000
@[expose] public section
namespace ATSP.Runtime.Flat
open BoxLP Prices Turing.MultiTapeTM

variable {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n)

/-- Equal terminals designate an anchored tour. -/
def feasible (s t : Fin n) (x : Amount (Fin n)) :=
  if s = t then TourFeasible x else PathFeasible s t x

theorem optimum :
    ∃ a : Initial.Output (Fin n),
      Initial.run standard {s,t} (terminals s t) c = some a ∧
      Initial.Valid {s,t} (terminals s t) c a ∧ feasible s t a.1 ∧
      (∀ y, feasible s t y → price c.cost a.1 ≤ price c.cost y) ∧
      compute ⟨n,(s,t),c⟩ = vector a.1 := by
  suffices ∃ a, Initial.run standard {s,t} (terminals s t) c = some a ∧
      Initial.Valid {s,t} (terminals s t) c a ∧ feasible s t a.1 ∧
      ∀ y, feasible s t y → price c.cost a.1 ≤ price c.cost y by
    obtain ⟨a,ha,hv,hf,hmin⟩ := this
    exact ⟨a,ha,hv,hf,hmin,solve_initial c s t ha⟩
  by_cases h : s = t
  · subst t
    have hz : terminals s s = 0 := by ext; simp [terminals]
    simp only [feasible,ite_true,hz,Finset.insert_eq_of_mem (Finset.mem_singleton_self s)]
    exact Initial.tour standard c s
  · simp only [feasible,ite_eq_right h]
    exact Initial.path standard c h

/-- A single machine builds all coefficients, optimizes and extracts
the arc coordinates. The bound includes all conversions on the metric.
The compatible price witness is only used to identify the primal solution. -/
theorem binary_primal :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n),
        ∃ x : Amount (Fin n), feasible s t x ∧
          (∀ y, feasible s t y → price c.cost x ≤ price c.cost y) ∧
          (∀ e, x e ≤ (Capacity.cap n : ℚ)) ∧
          let input := MetricTape.input c s t
          M.ComputesInTimeAndSpace input (encList encRat (vector x))
            (ct * (input.length+1)^dt) (cs * (input.length+1)^ds) := by
  obtain ⟨time,space,ht,hs,q,S,hS,M,hM⟩ := compute_time.exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro n c s t
  obtain ⟨a,_,hv,hf,ho,hx⟩ := optimum c s t
  have hw := hM ⟨n,(s,t),c⟩
  rw [hx] at hw
  have b := hv.bounded
  rw [Fintype.card_fin] at b
  exact ⟨a.1,hf,ho,b,hw.1,hw.2.1.mono (hct _),hw.2.2.mono (hcs _)⟩

end ATSP.Runtime.Flat
