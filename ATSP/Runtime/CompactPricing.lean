/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactPrograms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Pricing an arbitrary answer from the initial compact LP

Even if the optimum is not unique, the next pricing step can keep
the solver's primal vector. Removing diagonal entries costs nothing and
preserves the incidence and entering-cut rows.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Matrix

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V} {d : V → ℚ}
    {x : Amount V} {c : DirectedMetric V} {z : Col V → ℚ}

def strip (x : Amount V) : Amount V := fun e => if e.1 = e.2 then 0 else x e

theorem strip_price (x : Amount V) (c : DirectedMetric V) :
    price c.cost (strip x) = price c.cost x := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [strip,h,c.diag]

theorem strip_valid (h : Prices.Feasible B d x) : (initial B d).Valid (strip x) := by
  apply (initial_valid _ _ _).mpr
  refine ⟨⟨fun e => ?_,fun i => ?_,fun S => ?_⟩,fun i => by simp [strip]⟩
  · change 0 ≤ strip x e
    unfold strip
    split
    · exact le_rfl
    · exact h.nonneg _
  · rw [← h.balance,← Prices.div_eq,← Prices.div_eq]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e.1 = e.2 <;> simp [strip,Prices.incidence,he]
  · refine (h.cut S).trans_eq ?_
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have he : j ≠ i := fun eq => (mem_sdiff.mp hj).2 (eq.symm ▸ hi)
    simp [strip,he]

theorem Optimal.prices (hz : Optimal (initial B d) c z) :
    Prices.Optimal B d (Prices.arcCost c) (project z) := by
  refine ⟨((initial_valid B d _).mp hz.1.valid).1,fun u hu => ?_⟩
  obtain ⟨v,hv,eq⟩ := (strip_valid hu).extend
  have cmp := hz.2 v hv
  rw [evaluate,evaluate,eq,strip_price] at cmp
  rw [Prices.arc_price,Prices.arc_price]
  exact cmp

/-- An optimal matrix solution always admits an exact support price. -/
theorem Optimal.supports (hz : Optimal (initial B d) c z) :
    ∃ a : Prices.Col B → ℚ, Prices.Supports d (Prices.arcCost c) (project z) a := by
  have hx := hz.prices
  have hn : 0 ≤ Prices.rhs B (Prices.arcCost c) := by
    rintro (e|S)
    · exact c.nonneg _ _
    · exact le_rfl
  obtain ⟨a,y,ha,hy,he,heq⟩ :=
    Matrix.exists_dual_eq_of_bddAbove (Prices.constraints B) (Prices.rhs B (Prices.arcCost c))
      (Prices.objective B d) ⟨0, by rwa [mulVec_zero]⟩
      ⟨Prices.surplus B (project z) ⬝ᵥ Prices.rhs B (Prices.arcCost c),
        Set.forall_mem_image.mpr fun _ h' =>
          dotProduct_le_dotProduct_of_mulVec_le h' hx.toFeasible.surplus_spec.1
            hx.toFeasible.surplus_spec.2⟩
  have valid : Prices.Feasible B d (y ∘ Sum.inl) := by
    refine ⟨fun e => hy (.inl e),fun v => ?_,fun S => ?_⟩
    · rw [← Prices.eval_div,he]
      rfl
    · have h := congrFun he (.inl S)
      rw [Prices.eval_in] at h
      exact h.symm.le.trans (sub_le_self _ (hy _))
  rw [Prices.eval_cost] at heq
  refine ⟨a,fun S => ?_,fun e _ => ?_,(hx.minimal _ valid).trans_eq heq⟩
  · have hs := ha (.inr S)
    rw [Prices.eval_shore] at hs
    exact neg_nonpos.mp hs
  · rw [← Prices.eval_arc]
    exact ha (.inl e)

theorem Optimal.system (hz : Optimal (initial B d) c z) :
    ∃ (Y : Prices.Shore B → ℚ) (π : V → ℚ),
      Prices.System d (Prices.arcCost c) (project z) Y π := by
  obtain ⟨a,ha⟩ := Prices.exists_stable hz.supports
  obtain ⟨val,tight,eq⟩ := ha.1.exact hz.prices.toFeasible
  rw [Prices.eval_value] at val
  exact ⟨a ∘ Sum.inl,a ∘ Sum.inr,ha.1.nonneg,tight,fun _ _ => ha.laminar,
    fun _ => ha.strong,eq,val⟩

end ATSP.Runtime.Compact
