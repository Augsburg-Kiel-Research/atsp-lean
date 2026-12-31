/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Bounded
public import ATSP.Runtime.PriceSolve
public import ATSP.Runtime.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # An explicit cap on the original arc variables suffices -/

@[expose] public section
namespace ATSP.Runtime.Capacity
open Finset Relation Subtree

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset V}
    {x y : Amount V} {b : V → ℚ} {S : Finset V} {i j : V}

open Compact Matrix

variable {c : DirectedMetric V} {z : Col V → ℚ}

def Box (B : Finset V) (b : V → ℚ) (z : Col V → ℚ) : Prop :=
  (initial B b).Feasible z ∧ ∀ a, project z a ≤ (cap (Fintype.card V) : ℚ)

def Minimum (B : Finset V) (b : V → ℚ) (c : DirectedMetric V) (z : Col V → ℚ) : Prop :=
  Box B b z ∧ ∀ w, Box B b w → objective c ⬝ᵥ z ≤ objective c ⬝ᵥ w

theorem shrink (hb : ∀ v, -1 ≤ b v) (hz : (initial B b).Feasible z) (c : DirectedMetric V) :
    ∃ w, Box B b w ∧ objective c ⬝ᵥ w ≤ objective c ⬝ᵥ z := by
  obtain ⟨h,hd⟩ := (initial_valid _ _ _).mp hz.valid
  obtain ⟨y,hy,le,hu⟩ := bounded h hb
  have he (i) : y (i,i) = 0 := le_antisymm ((le _).trans_eq (hd i)) (hy.nonneg _)
  obtain ⟨w,hw,eq⟩ := ((initial_valid B b _).mpr ⟨hy,he⟩).extend
  refine ⟨w,⟨hw,eq.symm ▸ hu⟩,?_⟩
  rw [evaluate,evaluate,eq]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (le _) (c.nonneg _ _)

theorem Minimum.optimal (hz : Minimum B b c z) (hb : ∀ v, -1 ≤ b v) :
    Optimal (initial B b) c z := by
  refine ⟨hz.1.1,fun v hv => ?_⟩
  obtain ⟨w,hw,le⟩ := shrink hb hv c
  exact (hz.2 w hw).trans le

theorem cap_solver (hb : ∀ v, -1 ≤ b v) (hz : ∃ v, Optimal (initial B b) c v) :
    (∃ w, Minimum B b c w) ∧ ∀ w, Minimum B b c w →
      Optimal (initial B b) c w ∧ ∀ a, project w a ≤ (cap (Fintype.card V) : ℚ) := by
  obtain ⟨v,hv⟩ := hz
  obtain ⟨w,hw,le⟩ := shrink hb hv.1 c
  exact ⟨⟨w,hw,fun u hu => le.trans (hv.2 u hu.1)⟩,fun _ h => ⟨h.optimal hb,h.1.2⟩⟩

theorem tour (c : DirectedMetric V) (r : V) :
    (∃ w, Minimum {r} 0 c w) ∧ ∀ w, Minimum {r} 0 c w →
      Optimal (Compact.tour r) c w ∧ ∀ a, project w a ≤ (cap (Fintype.card V) : ℚ) :=
  cap_solver (fun _ => neg_nonpos.mpr zero_le_one) (tour_solver r c).1

theorem path {s t : V} (c : DirectedMetric V) (hst : s ≠ t) :
    (∃ w, Minimum {s,t} (Prices.terminals s t) c w) ∧
    ∀ w, Minimum {s,t} (Prices.terminals s t) c w →
      Optimal (Compact.path s t) c w ∧ ∀ a, project w a ≤ (cap (Fintype.card V) : ℚ) := by
  apply cap_solver _ (path_solver hst c).1
  intro v
  unfold Prices.terminals
  split_ifs <;> norm_num

end ATSP.Runtime.Capacity
