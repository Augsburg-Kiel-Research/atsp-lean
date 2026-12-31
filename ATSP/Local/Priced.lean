/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.OrdinaryMean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The fractional bounds for all nodes on one schedule -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V} {F : Control f S} {i : Fin n}

def flip (g : Lines) : Lines := fun P o => g P (!o)

/-- The gate network only depends on the named ports and codes.
The certificate justifying their price may depend on the scale law. -/
inductive GenericPriced (F : Control f S) (i : Fin n) : Lines → Prop
  | regular (L : ℚ) (hd : Diameter x Y (f i).zone (f i).i (f i).j L) : GenericPriced F i (ordinaryLines F i L)
  | forward (hc : Clear F i)
      (a : GenericDecision x (F.lower i) Y (f i).prior (f i).zone)
      (hi : (f i).i = a.H.start.val) (hj : (f i).j = a.H.stop.val)
      (hl : (f i).l = a.H.trail) : GenericPriced F i a.lines
  | backward (hc : Clear F i)
      (a : GenericDecision (rev x) (opposite x (F.lower i)) Y (f i).prior (f i).zone)
      (hi : (f i).i = a.H.stop.val) (hj : (f i).j = a.H.start.val)
      (hl : (f i).i :: (f i).l = (a.H.start.val :: a.H.trail).reverse) : GenericPriced F i (flip a.lines)

inductive Priced (F : Control f S) (i : Fin n) : Lines → Prop
  | regular (L : ℚ) (hd : Diameter x Y (f i).zone (f i).i (f i).j L)
      (ho : Routine (f i) (F.lower i) (Clear F i)) : Priced F i (ordinaryLines F i L)
  | forward (hc : Clear F i)
      (a : Decision x (F.lower i) Y (f i).prior (f i).zone)
      (hi : (f i).i = a.H.start.val) (hj : (f i).j = a.H.stop.val)
      (hl : (f i).l = a.H.trail) : Priced F i a.lines
  | backward (hc : Clear F i)
      (a : Decision (rev x) (opposite x (F.lower i)) Y (f i).prior (f i).zone)
      (hi : (f i).i = a.H.stop.val) (hj : (f i).j = a.H.start.val)
      (hl : (f i).i :: (f i).l = (a.H.start.val :: a.H.trail).reverse) : Priced F i (flip a.lines)

theorem Priced.generic {g : Lines} (hg : Priced F i g) : GenericPriced F i g := by
  cases hg with
  | regular L hd _ => exact .regular L hd
  | forward hc a hi hj hl => exact .forward hc a.toGenericDecision hi hj hl
  | backward hc a hi hj hl => exact .backward hc a.toGenericDecision hi hj hl

theorem exists_priced (h : Chosen (f i) (F.lower i) (Clear F i)) : ∃ g, Priced F i g := by
  rcases h with ho|⟨hc,⟨a,hi,hj,hl⟩|⟨a,hi,hj,hl⟩⟩
  · obtain ⟨L,hd⟩ := ho.1.farthest
    exact ⟨_,.regular L hd ho⟩
  · exact ⟨_,.forward hc a hi hj hl⟩
  · exact ⟨_,.backward hc a hi hj hl⟩

theorem flip_mean (g : Lines) (Q : Finset ℚ) (μ : Scale.Law) :
    Scale.expectation μ (Scale.value (lift (flip g)) Q) =
      Scale.expectation μ (Scale.value (lift g) Q) := by
  unfold Scale.expectation
  exact Scale.avg_congr fun _ _ => congrArg (· / 2) (add_comm _ _)

theorem Priced.mean {g : Lines} (hg : Priced F i g)
    (D : Scale.Distribution (Scale.cuts (thresholds F)) Scales.rows)
    (h : System 0 (arcCost c) x Y π) (stable : Stable F) :
    Scale.expectation D.law (Scale.value (lift g) (thresholds F)) ≤
      (Scale.allowance + 4*Scale.eps) * (f i).A := by
  have hn : (0:ℝ) ≤ (f i).A := by
    rw [Rat.cast_nonneg]
    exact sum_nonneg fun R _ =>
      mul_nonneg (residual_nonneg h.nonneg _ R) (hit_nonneg _ _ _)
  have he : 0 ≤ Scale.eps := by unfold Scale.eps; norm_num
  cases hg with
  | regular L hd ho =>
    exact (usual_mean F i D h stable hd ho).trans (mul_le_mul_of_nonneg_right (by linarith) hn)
  | forward _ a hi _ hl =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show Scale.allowance ≤ Scale.allowance + 4*Scale.eps by linarith) hn)
    rw [Node.A,hi,hl]
    exact a.cost_bound D (cut F i false) (f i).block h
  | backward _ a _ _ hl =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show Scale.allowance ≤ Scale.allowance + 4*Scale.eps by linarith) hn)
    rw [flip_mean]
    have eq : (f i).A = coverage (residual Y (f i).prior) a.H.start a.H.trail := by
      simp only [Node.A,coverage,hit,hl,List.toFinset_reverse]
    rw [eq]
    exact a.cost_bound D (cut F i true) (reverse_block (f i).block) (reverse_system h F.feasible)

end ATSP.Local
