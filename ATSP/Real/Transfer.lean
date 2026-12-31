/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Real.Primal
public import ATSP.Real.Dual
import Mathlib.Tactic.Linarith

/-! # Exact comparison of the rational and real LP benchmarks

A rational primal witness supplies boundedness for the dual. Its
optimum compares with any real primal solution. A positive diagonal
penalty lets us recover zero diagonal while keeping the same price.
-/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.RealLP
open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset V} {b : V → ℚ}
    {x : V × V → ℝ} {s t : V}

private theorem flatten {q : Prices.Row B → ℚ} (hq : 0 ≤ q)
    (he : q ᵥ* Prices.constraints B = Prices.objective B b) :
    Prices.Feasible B b (q ∘ Sum.inl) := by
  refine ⟨fun e => hq (.inl e),?_,?_⟩
  · intro i
    rw [← Prices.eval_div,he]
    rfl
  · intro S
    have hh := congrFun he (.inl S)
    rw [Prices.eval_in] at hh
    change ATSP.incoming _ _ - _ = (1:ℚ) at hh
    have hn : 0 ≤ q (.inr S) := hq _
    linarith

theorem transfer (c : DirectedMetric V) (hu : ∃ u, Prices.Feasible B b u)
    (hx : Feasible B b x) (hd : ∀ i, x (i,i) = 0) :
    ∃ z, Prices.Feasible B b z ∧ (∀ i, z (i,i) = 0) ∧ (ATSP.price c.cost z : ℝ) ≤ price c x := by
  have hc : 0 ≤ Prices.penalized c := by
    intro e
    unfold Prices.penalized
    split
    · exact zero_le_one
    · exact c.nonneg _ _
  have hb : 0 ≤ Prices.rhs B (Prices.penalized c) := by
    rintro (e|S)
    · exact hc e
    · exact le_rfl
  obtain ⟨z,hz,Y,π,H⟩ := Prices.exists_system hc hu
  have diag (i) : z (i,i) = 0 := by
    by_contra hn
    have hh := H.cost (i,i) ((show 0 ≤ z (i,i) from hz.nonneg _).lt_of_ne (Ne.symm hn))
    simp [Prices.charge,Prices.enters,Prices.penalized] at hh
  refine ⟨z,hz.toFeasible,diag,?_⟩
  obtain ⟨u,h⟩ := hu
  obtain ⟨y,hy,hf,hprice⟩ := hx.encode c hd
  obtain ⟨q,hq,he,le⟩ := rational_le (Prices.constraints B) _ _ hb
    h.surplus_spec.1 h.surplus_spec.2 hy hf
  rw [hprice,Prices.eval_cost] at le
  rw [← Prices.penalized_price c diag]
  exact le_trans (Rat.cast_le.mpr (hz.minimal _ (flatten hq he))) le

theorem TourFeasible.rational (h : TourFeasible x) (c : DirectedMetric V) (r : V) :
    ∃ z, ATSP.TourFeasible z ∧ (ATSP.price c.cost z : ℝ) ≤ price c x := by
  obtain ⟨u,hu,_⟩ := Prices.tour c r
  obtain ⟨z,hz,hd,hp⟩ := transfer c ⟨u,((Prices.tour_iff r).mp hu).1⟩ (h.feasible r) h.diag
  exact ⟨z,(Prices.tour_iff r).mpr ⟨hz,hd⟩,hp⟩

theorem PathFeasible.rational (h : PathFeasible s t x) (c : DirectedMetric V) :
    ∃ z, ATSP.PathFeasible s t z ∧ (ATSP.price c.cost z : ℝ) ≤ price c x := by
  obtain ⟨u,hu,_⟩ := Prices.path c h.distinct
  obtain ⟨z,hz,hd,hp⟩ := transfer c
    ⟨u,((Prices.path_iff h.distinct).mp hu).1⟩ h.feasible h.diag
  exact ⟨z,(Prices.path_iff h.distinct).mpr ⟨hz,hd⟩,hp⟩

end ATSP.RealLP
