/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.RootFlows
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Routing prescribed supplies on local arcs

The cut test permits an arbitrary set of unrestricted vertices. These include the
designated images of the rank under consideration in Lemma 1.
-/

@[expose] public section
namespace ATSP.Rank
open Finset Cslib.WeightedCut Cslib.Algorithms.Lean.MaxFlow

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Aug (V : Type*) := Option (Option V)

private def cap (w : Amount V) (a b : V → ℚ) : Aug V → Aug V → ℚ
  | none, some (some j) => a j
  | some (some i), some none => b i
  | some (some i), some (some j) => w (i,j)
  | _, _ => 0

private theorem sum_on {U : Type*} [Fintype U] [DecidableEq U]
    (S : Finset U) (f : U → ℚ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp

private theorem cut_decomp (w : Amount V) (a b : V → ℚ) (S : Finset (Aug V))
    (hs : none ∈ S) (ht : some none ∉ S) :
    let X := univ.filter fun i => some (some i) ∈ S
    cutWeight (cap w a b) S = (∑ i ∈ univ \ X, a i) + ((∑ i ∈ X, b i) + outgoing w X) := by
  let X := univ.filter fun i => some (some i) ∈ S
  have inside (f : Aug V → ℚ) :
      ∑ i ∈ S, f i = f none + ∑ i ∈ X, f (some (some i)) := by
    rw [sum_on, Fintype.sum_option, Fintype.sum_option]
    simp only [hs, ht, ite_true, ite_false, zero_add, X, sum_filter]
  have outside (f : Aug V → ℚ) :
      ∑ j ∈ univ \ S, f j = f (some none) + ∑ j ∈ univ \ X, f (some (some j)) := by
    rw [sum_on, Fintype.sum_option, Fintype.sum_option, sum_on (univ \ X)]
    simp [hs, ht, X]
  dsimp only
  rw [cutWeight, inside]
  simp only [outside, cap, zero_add, sum_add_distrib, outgoing, X]

private theorem solve (w : Amount V) (a b : V → ℚ)
    (hw : ∀ e, 0 ≤ w e) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ X : Finset V, ∑ i ∈ X, a i ≤ (∑ i ∈ X, b i) + outgoing w X) :
    ∃ f : Amount V, (∀ e, 0 ≤ f e ∧ f e ≤ w e) ∧ ∀ i, a i ≤ b i + div f i := by
  let s : Aug V := none
  let t : Aug V := some none
  let v : V → Aug V := fun i => some (some i)
  have st : s ≠ t := by simp [s,t]
  have hn : ∀ i j, 0 ≤ cap w a b i j := by
    rintro (_|_|i) (_|_|j) <;> simp only [cap] <;> first | exact ha _ | exact hb _ | exact hw _ | exact le_rfl
  obtain ⟨g, hg, opt⟩ := exists_isMaxRealFlow hn s t
  obtain ⟨S, hs, ht, eq⟩ := exists_cutWeight_eq_minRealCutBetween (cap w a b) st
  have hval : ∑ i, a i ≤ realNetOut g s := by
    rw [WithTop.coe_injective (((isMaxRealFlow_minRealCutBetween hn st).mp opt).trans eq.symm)]
    let X := univ.filter fun i => v i ∈ S
    rw [cut_decomp _ _ _ _ hs ht, ← sum_sdiff (subset_univ X) (f := a)]
    exact add_le_add le_rfl (hc X)
  have hzero (i : Aug V) : g (i,s) = 0 := by
    apply le_antisymm _ (hg.1 i s)
    exact (hg.2.1 i s).trans (by cases i with
      | none => exact le_rfl
      | some o => cases o <;> exact le_rfl)
  have hzero' (i : Aug V) : g (t,i) = 0 := by
    apply le_antisymm _ (hg.1 t i)
    exact (hg.2.1 t i).trans (by cases i with
      | none => exact le_rfl
      | some o => cases o <;> exact le_rfl)
  have hst : g (s,t) = 0 := le_antisymm (hg.2.1 s t) (hg.1 s t)
  have sat (i : V) : g (s,v i) = a i := by
    have hu : ∀ j ∈ (univ : Finset V), g (s,v j) ≤ a j := fun j _ => hg.2.1 s (v j)
    have he : ∑ j, g (s,v j) = ∑ j, a j := by
      apply le_antisymm (sum_le_sum hu)
      rw [realNetOut, sum_eq_zero (fun i _ => hzero i), sub_zero,
        Fintype.sum_option, Fintype.sum_option] at hval
      change ∑ j, a j ≤ g (s,s) + (g (s,t) + ∑ j, g (s,v j)) at hval
      rwa [hzero s, hst, zero_add, zero_add] at hval
    exact (sum_eq_sum_iff_of_le hu).mp he i (mem_univ i)
  let f : Amount V := fun e => g (v e.1,v e.2)
  refine ⟨f, fun e => ⟨hg.1 _ _, hg.2.1 _ _⟩, fun i => ?_⟩
  have bal := hg.2.2 (v i) (by simp [v,s]) (by simp [v,t])
  simp only [Fintype.sum_option] at bal
  change g (s,v i) + (g (t,v i) + ∑ j, f (j,i)) =
    g (v i,s) + (g (v i,t) + ∑ j, f (i,j)) at bal
  rw [sat, hzero', hzero, zero_add, zero_add] at bal
  have ub : g (v i,t) ≤ b i := hg.2.1 _ _
  unfold div
  linarith

/-- Rational feasible flow with lower bounds on the divergence at vertices in
`N`. The two nonnegative terms allow signed requirements. -/
theorem route (w : Amount V) (a b : V → ℚ) (N : Finset V)
    (hw : ∀ e, 0 ≤ w e) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ X : Finset V, X ⊆ N → ∑ i ∈ X, a i ≤ (∑ i ∈ X, b i) + outgoing w X) :
    ∃ f : Amount V, (∀ e, 0 ≤ f e ∧ f e ≤ w e) ∧ ∀ i ∈ N, a i ≤ b i + div f i := by
  let b' (i : V) := if i ∈ N then b i else ∑ j, a j
  have hp (i : V) : 0 ≤ b' i := by
    by_cases h : i ∈ N
    · simpa only [b', h, ite_true] using hb i
    · simpa only [b', h, ite_false] using sum_nonneg (s := univ) (fun j _ => ha j)
  have hcut (X : Finset V) : ∑ i ∈ X, a i ≤ (∑ i ∈ X, b' i) + outgoing w X := by
    by_cases h : X ⊆ N
    · rw [sum_congr (s₁ := X) rfl (fun i hi => show b' i = b i from ite_eq_left (h hi))]
      exact hc X h
    · obtain ⟨i, hi⟩ := sdiff_nonempty.mpr h
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hi
      have hsum : ∑ j ∈ X, a j ≤ ∑ j, a j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ X) fun j _ _ => ha j
      have hbig := single_le_sum (f := b') (fun j _ => hp j) hx
      rw [show b' i = ∑ j, a j from ite_eq_right hn] at hbig
      exact (hsum.trans hbig).trans (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw _))
  obtain ⟨f, hf, he⟩ := solve w a b' hw ha hp hcut
  refine ⟨f, hf, fun i hi => ?_⟩
  simpa only [b', hi, ite_true] using he i

end ATSP.Rank
