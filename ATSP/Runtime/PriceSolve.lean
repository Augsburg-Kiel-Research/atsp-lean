/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PricePool
public import ATSP.Runtime.TariffLP
public import ATSP.Runtime.CompactPricing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two compact LPs for a primal optimum and strongly connected laminar prices -/

@[expose] public section
namespace ATSP.Prices.Compact
open Matrix Finset Network.Portions

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
    {b : V → ℚ} {c x : Amount V} {z : Col B → ℚ}

namespace TariffLP

def Maximum (B : Finset V) (b : V → ℚ) (c x : Amount V) (w : Col V → ℚ) :=
  matrix B b x *ᵥ w ≤ rhs c x ∧
  ∀ y, matrix B b x *ᵥ y ≤ rhs c x → objective V ⬝ᵥ y ≤ objective V ⬝ᵥ w

theorem attained (hs : ∃ z, Supports b c x (B := B) z) :
    ∃ w, Maximum B b c x w := by
  obtain ⟨z,hz⟩ := hs
  have hp := pack_fits hz
  have above : BddAbove ((objective V ⬝ᵥ ·) '' {y | matrix B b x *ᵥ y ≤ rhs c x}) := by
    refine ⟨0,Set.forall_mem_image.mpr fun y hy => ?_⟩
    rw [eval_objective,neg_nonpos]
    exact fee_nn ((feasible B b c x y).mp hy)
  obtain ⟨w,hw,hm⟩ := Matrix.exists_isGreatest_of_bddAbove (matrix B b x) (rhs c x)
    (objective V) ⟨encode (pack z),(feasible_encode _ _ _ _ _).mpr hp⟩ above
  exact ⟨w,hw,fun y hy => hm.2 ⟨y,hy,rfl⟩⟩

variable {w : Col V → ℚ}

theorem Maximum.best (h : Maximum B b c x w) : Best B b c x (unpack w) := by
  refine ⟨(feasible _ _ _ _ _).mp h.1,fun p hp => ?_⟩
  have hh := h.2 _ ((feasible_encode _ _ _ _ _).mpr hp)
  rwa [eval_objective,eval_objective,unpack_encode,neg_le_neg_iff] at hh

theorem Maximum.system (h : Maximum B b c x w) (hx : Prices.Feasible B b x) :
    System b c x (prices (unpack w) B) (unpack w).π :=
  h.best.system hx

end TariffLP

/-- Starting with the compact primal solver's actual answer, one extra LP
and at most n² level sets suffice for all the dual price equations. -/
theorem after_initial {c : DirectedMetric V} {y : ATSP.Runtime.Compact.Col V → ℚ}
    (hy : ATSP.Runtime.Compact.Optimal (ATSP.Runtime.Compact.initial B b) c y) :
    let a := ATSP.Runtime.Compact.project y
    (∃ w, TariffLP.Maximum B b (arcCost c) a w) ∧
    ∀ w, TariffLP.Maximum B b (arcCost c) a w →
      let p := TariffLP.unpack w
      System b (arcCost c) a (prices p B) p.π ∧
      (pool p).card ≤ Fintype.card V ^ 2 ∧
      ∀ S : Shore B, prices p B S ≠ 0 → S.val ∈ pool p := by
  exact ⟨TariffLP.attained hy.supports,
    fun _ h => ⟨h.system hy.prices.toFeasible,pool_le _,fun _ => priced_mem⟩⟩

end ATSP.Prices.Compact
