/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import Mathlib.Tactic.Linarith

/-! # A compact formulation of the circulation relaxation (Section 2)

The capacities are shared by independent tests. Adding their loads together
would define a different relaxation.
-/

@[expose] public section
namespace ATSP
open Finset Cslib.WeightedCut Cslib.Algorithms.Lean.MaxFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_div (x : Amount V) (S : Finset V) :
    ∑ i ∈ S, div x i = outgoing x S - incoming x S := by
  have split (f : V → V → ℚ) :
      ∑ i ∈ S, ∑ j, f i j =
      (∑ i ∈ S, ∑ j ∈ univ \ S, f i j) + ∑ i ∈ S, ∑ j ∈ S, f i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_sdiff (subset_univ S)).symm
  unfold div outgoing incoming
  rw [sum_sub_distrib, split (fun i j => x (i,j)), split (fun i j => x (j,i)),
    sum_comm (s := S) (t := S) (f := fun i j => x (j,i)), add_sub_add_right_eq_sub]

theorem cut_balance {x : Amount V} (h : ∀ i, div x i = 0) (S : Finset V) :
    outgoing x S = incoming x S :=
  sub_eq_zero.mp ((sum_div x S).symm.trans (sum_eq_zero fun i _ => h i))

theorem outgoing_compl (x : Amount V) (S : Finset V) :
    outgoing x (univ \ S) = incoming x S := by
  rw [outgoing, Finset.sdiff_sdiff_eq_self (subset_univ S), sum_comm]
  rfl

/-- An independent unit of flow from the root to each other vertex. -/
def RootFlows (r : V) (x : Amount V) : Prop :=
  ∀ t, r ≠ t → ∃ f : Amount V,
    IsFeasibleRealFlow (fun i j => x (i,j)) r t f ∧ div f r = 1

private theorem unit_of_cuts {x : Amount V} (hx : ∀ e, 0 ≤ x e)
    {r t : V} (hrt : r ≠ t)
    (cuts : ∀ S : Finset V, r ∈ S → t ∉ S → 1 ≤ outgoing x S) :
    ∃ f : Amount V, IsFeasibleRealFlow (fun i j => x (i,j)) r t f ∧ div f r = 1 := by
  let W := fun i j => x (i,j)
  have hn : ∀ i j, 0 ≤ W i j := fun i j => hx (i,j)
  obtain ⟨f, hf, opt⟩ := exists_isMaxRealFlow hn r t
  obtain ⟨S, hr, ht, he⟩ := exists_cutWeight_eq_minRealCutBetween W hrt
  have eq := (isMaxRealFlow_minRealCutBetween hn hrt).mp opt
  have h : 1 ≤ realNetOut f r := by
    rw [WithTop.coe_injective (eq.trans he.symm)]
    exact cuts S hr ht
  have pos : 0 < realNetOut f r := zero_lt_one.trans_le h
  let a := (realNetOut f r)⁻¹
  have ha : 0 ≤ a := (inv_pos.mpr pos).le
  have hb : a ≤ 1 := inv_le_one_of_one_le₀ h
  refine ⟨a • f, ⟨fun i j => mul_nonneg ha (hf.1 i j), ?_, ?_⟩, ?_⟩
  · intro i j
    exact (mul_le_of_le_one_left (hf.1 i j) hb).trans (hf.2.1 i j)
  · intro v hvr hvt
    apply Eq.symm
    apply sub_eq_zero.mp
    change realNetOut (a • f) v = 0
    rw [realNetOut_smul, hf.realNetOut_eq_zero hvr hvt, mul_zero]
  · change realNetOut (a • f) r = 1
    rw [realNetOut_smul]
    exact inv_mul_cancel₀ pos.ne'

/-- The nontrivial cuts in (1) can be replaced by at most |V|−1 flow tables. -/
theorem tourFeasible_iff_rootFlows (r : V) (x : Amount V) :
    TourFeasible x ↔ (∀ e, 0 ≤ x e) ∧ (∀ i, x (i,i) = 0) ∧
      (∀ i, div x i = 0) ∧ RootFlows r x := by
  constructor
  · intro h
    refine ⟨h.nonneg, h.diag, h.balance, fun t hrt => unit_of_cuts h.nonneg hrt ?_⟩
    intro S hr ht
    rw [cut_balance h.balance]
    exact h.cut S ⟨r, hr⟩ (fun he => ht (he.symm ▸ mem_univ t))
  · rintro ⟨hn, hd, hb, flows⟩
    have bound (S : Finset V) (hr : r ∈ S) (t : V) (ht : t ∉ S) : 1 ≤ outgoing x S := by
      obtain ⟨f, hf, hval⟩ := flows t (fun h => ht (h ▸ hr))
      exact hval.ge.trans (hf.realNetOut_le_cutWeight hr ht)
    refine ⟨hn, hd, hb, fun S hS hs => ?_⟩
    by_cases hr : r ∈ S
    · obtain ⟨t, ht⟩ := sdiff_nonempty.mpr (show ¬univ ⊆ S from
        fun h => hs (Subset.antisymm (subset_univ S) h))
      rw [← cut_balance hb]
      exact bound S hr t (mem_sdiff.mp ht).2
    · obtain ⟨t, ht⟩ := hS
      rw [← outgoing_compl]
      exact bound _ (mem_sdiff.mpr ⟨mem_univ _, hr⟩) t (fun h => (mem_sdiff.mp h).2 ht)

end ATSP
