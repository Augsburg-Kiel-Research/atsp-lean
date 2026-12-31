/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Real.Transfer
public import ATSP.Runtime.FlatMachine
import Mathlib.Data.Rat.Cast.Order

/-! # The binary primal algorithm attains the real LP optimum -/

@[expose] public section
noncomputable section
namespace ATSP.RealLP
open Turing.MultiTapeTM

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {z : Amount V}

def embed (z : Amount V) : V × V → ℝ := fun e => (z e : ℝ)

omit [DecidableEq V] in
theorem price_embed (c : DirectedMetric V) (z : Amount V) :
    price c (embed z) = (ATSP.price c.cost z : ℝ) := by
  simp only [price,embed,ATSP.price,Rat.cast_sum,Rat.cast_mul]

omit [DecidableEq V] in
theorem div_embed (z : Amount V) (i : V) :
    div (embed z) i = (ATSP.div z i : ℝ) := by
  simp only [div,embed,ATSP.div,Rat.cast_sub,Rat.cast_sum]

theorem incoming_embed (z : Amount V) (S : Finset V) :
    incoming (embed z) S = (ATSP.incoming z S : ℝ) := by
  simp only [incoming,embed,ATSP.incoming,Rat.cast_sum]

theorem tour_embed (h : ATSP.TourFeasible z) : TourFeasible (embed z) := by
  refine ⟨fun e => Rat.cast_nonneg.mpr (h.nonneg e),?_,?_,?_⟩
  · intro v
    simp [embed,h.diag]
  · intro v
    simp [div_embed,h.balance]
  · intro S hS hn
    rw [incoming_embed]
    exact_mod_cast h.cut S hS hn

theorem path_embed (h : ATSP.PathFeasible s t z) : PathFeasible s t (embed z) := by
  refine ⟨h.distinct,fun e => Rat.cast_nonneg.mpr (h.nonneg e),?_,?_,?_⟩
  · intro v
    simp [embed,h.diag]
  · intro v
    simp [div_embed,h.balance,apply_ite Rat.cast]
  · intro S hS hs ht
    rw [incoming_embed]
    exact_mod_cast h.cut S hS hs ht

def feasible (s t : V) (x : V × V → ℝ) :=
  if s = t then TourFeasible x else PathFeasible s t x

theorem binary_optimum :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n),
        ∃ x : Amount (Fin n), feasible s t (embed x) ∧
          (∀ y, feasible s t y → price c (embed x) ≤ price c y) ∧
          let input := Runtime.MetricTape.input c s t
          M.ComputesInTimeAndSpace input (encList encRat (Runtime.Flat.vector x))
            (ct * (input.length+1)^dt) (cs * (input.length+1)^ds) := by
  obtain ⟨q,ct,dt,cs,ds,S,hS,M,hM⟩ := Runtime.Flat.binary_primal
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro n c s t
  obtain ⟨x,hx,ho,_,work⟩ := hM c s t
  refine ⟨x,?_,?_,work⟩
  · unfold feasible
    unfold Runtime.Flat.feasible at hx
    split <;> rename_i hh
    · exact tour_embed (by simpa only [hh,ite_true] using hx)
    · exact path_embed (by simpa only [hh,ite_false] using hx)
  · intro y hy
    rw [price_embed]
    have lift : ∃ z, Runtime.Flat.feasible s t z ∧ (ATSP.price c.cost z : ℝ) ≤ price c y := by
      by_cases h : s = t
      · simp only [feasible,Runtime.Flat.feasible,h,ite_true] at hy ⊢
        exact hy.rational c t
      · simp only [feasible,Runtime.Flat.feasible,h,ite_false] at hy ⊢
        exact hy.rational c
    obtain ⟨z,hz,hp⟩ := lift
    exact (Rat.cast_le.mpr (ho z hz)).trans hp

end ATSP.RealLP
