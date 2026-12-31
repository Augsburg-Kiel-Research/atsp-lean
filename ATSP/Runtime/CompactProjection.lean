/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactMatrix
public import ATSP.LP.Optima
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact projection of the compact cut program

For each feasible original amount, any collection of independent
routing witnesses determines all the slack variables. Conversely, every
nonnegative solution of the equalities supplies all the cut bounds.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Matrix

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {p : Input V} {z : Col V → ℚ} {y : Amount V}

namespace Input

structure Valid (p : Input V) (y : Amount V) : Prop where
  nonneg : 0 ≤ y
  balance : ∀ i, div y i = p.balance i
  lock : ∀ e, p.lock e → y e = p.fixed e
  cap : 0 ≤ p.capacity y
  cut : ∀ D : Subtree.Part p.block, p.demand ≤ incoming (p.capacity y) D.val

theorem Feasible.valid (hz : p.Feasible z) : p.Valid (project z) := by
  obtain ⟨hb,hl,hc,hs,hu⟩ := (p.equations z).mp hz.2
  refine ⟨fun e => hz.1 (arc e), hb, hl, fun e => (hz.1 (cap e)).trans_eq (hc e), ?_⟩
  apply Routed.cuts
  refine ⟨fun t => z ∘ flow t,fun t e => ⟨hz.1 _,?_⟩,fun t i hi => ?_⟩
  · exact (sub_nonneg.mp ((hz.1 _).trans_eq (hs t e))).trans_eq (hc e)
  · have hh := (hz.1 _).trans_eq (hu t i)
    rw [ite_eq_left hi] at hh
    exact sub_nonneg.mp hh

def extend (p : Input V) (y : Amount V) (f : V → Amount V) : Col V → ℚ :=
  Sum.elim y <| Sum.elim (p.capacity y) <| Sum.elim (fun a => f a.1 a.2) <|
  Sum.elim (fun a => p.capacity y a.2 - f a.1 a.2)
    (fun a => if a.2 ∈ p.block then -div (f a.1) a.2 -
      (if a.2 = a.1 then p.demand else 0) else 0)

theorem Valid.extend (h : p.Valid y) :
    ∃ z, p.Feasible z ∧ project z = y := by
  obtain ⟨f,hf,hr⟩ := routed_of_cuts h.cap h.cut
  refine ⟨p.extend y f, ⟨?_, (p.equations _).mpr
    ⟨h.balance,h.lock,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩, rfl⟩
  rintro (e|e|⟨t,e⟩|⟨t,e⟩|⟨t,i⟩)
  · exact h.nonneg _
  · exact h.cap _
  · exact (hf t e).1
  · exact sub_nonneg.mpr (hf t e).2
  · change 0 ≤ if i ∈ p.block then -div (f t) i - (if i = t then p.demand else 0) else 0
    split
    · next hi => exact sub_nonneg.mpr (hr t i hi)
    · exact le_rfl

theorem projection (p : Input V) (y : Amount V) :
    (∃ z, p.Feasible z ∧ project z = y) ↔ p.Valid y := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz.valid
  · exact Valid.extend

end Input

/-- Auxiliary copies make no contribution to the cost. -/
def objective (c : DirectedMetric V) : Col V → ℚ :=
  Sum.elim (Prices.arcCost c) 0

omit [DecidableEq V] in
theorem evaluate (c : DirectedMetric V) (z : Col V → ℚ) :
    objective c ⬝ᵥ z = price c.cost (project z) := by
  rw [← Prices.arc_price]
  simp [objective,dotProduct,Fintype.sum_sum_type,project,arc]

def Optimal (p : Input V) (c : DirectedMetric V) (z : Col V → ℚ) :=
  p.Feasible z ∧ ∀ u, p.Feasible u → objective c ⬝ᵥ z ≤ objective c ⬝ᵥ u

theorem optimum {R : Amount V → Prop} (proj : ∀ y, p.Valid y ↔ R y)
    (c : DirectedMetric V) (y : Amount V) :
    (∃ z, Optimal p c z ∧ project z = y) ↔
      R y ∧ ∀ u, R u → price c.cost y ≤ price c.cost u := by
  constructor
  · rintro ⟨z,⟨hz,hm⟩,rfl⟩
    refine ⟨(proj _).mp hz.valid,fun u hu => ?_⟩
    obtain ⟨v,hv,rfl⟩ := ((proj u).mpr hu).extend
    rw [← evaluate,← evaluate]
    exact hm v hv
  · rintro ⟨hy,hm⟩
    obtain ⟨z,hz,rfl⟩ := ((proj y).mpr hy).extend
    refine ⟨z,⟨hz,fun v hv => ?_⟩,rfl⟩
    rw [evaluate,evaluate]
    exact hm _ ((proj _).mp hv.valid)

end ATSP.Runtime.Compact
