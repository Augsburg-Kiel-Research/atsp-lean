/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Cover.Finite
public import ATSP.Cover.Tolls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The finite-size deduction from the enlarged-seed estimate (22)

The interval paths are represented by their sets of visits and endpoints.
The toll of each subpath equals the sum of the prices it meets but does not
start in. A two- or three-path seed is a closed support walk. No price is
assumed strictly positive, and the final implication also allows P = 0.
-/

@[expose] public section
namespace ATSP.Cover.Marks

open Finset Cslib.Algorithms.Lean.TSP
variable {V D : Type*} [DecidableEq V] [Fintype D]

/-- Vertex share, met prices, and one interval path's toll. -/
def share (R : D → Finset V) (Y : D → ℚ) (v : V) : ℚ := ∑ d, part (R d) (Y d) v

def covered (R : D → Finset V) (Y : D → ℚ) (S : Finset V) : ℚ := ∑ d, met (R d) (Y d) S

def pathToll (R : D → Finset V) (Y : D → ℚ) (u : V) (X : Finset V) : ℚ :=
  ∑ d, toll (R d) (Y d) u X

/-- Concatenations of two or three interval paths, retaining both their
combined visit set and their total toll. -/
inductive Seed (H : Paths V) (R : D → Finset V) (Y : D → ℚ) : Finset V → ℚ → Prop where
  | pair {a b : V} {X W : Finset V} (hx : H.route a b X) (hw : H.route b a W) :
    Seed H R Y (X ∪ W) (pathToll R Y a X + pathToll R Y b W)
  | triple {a b c : V} {X W Z : Finset V} (hx : H.route a b X)
      (hw : H.route b c W) (hz : H.route c a Z) :
    Seed H R Y (X ∪ W ∪ Z) (pathToll R Y a X + pathToll R Y b W + pathToll R Y c Z)

variable {R : D → Finset V} {Y : D → ℚ}

theorem covered_nonneg (hY : ∀ d, 0 ≤ Y d) (R : D → Finset V) (S : Finset V) :
    0 ≤ covered R Y S := by
  apply sum_nonneg
  intro d _
  unfold met
  split
  · exact le_rfl
  · exact hY d

variable [Fintype V]

theorem share_total (hR : ∀ d, (R d).Nonempty) (Y : D → ℚ) :
    ∑ v, share R Y v = ∑ d, Y d := by
  unfold share
  rw [sum_comm]
  exact sum_congr rfl fun d _ => part_sum (hR d) _

/-- Equation (23). Choose the marks and the seed using all the available
interval paths. The selected closed walk visits a vertex of largest share. -/
theorem seed_saving (H : Paths V) (hR : ∀ d, (R d).Nonempty) (hY : ∀ d, 0 ≤ Y d)
    (hn : 14 ≤ Fintype.card V) :
    ∃ S W, Seed H R Y S W ∧
      saving (Fintype.card V) (∑ d, Y d) ≤ 3585 / 1000 * covered R Y S - W := by
  obtain ⟨m,b,ht⟩ := exists_top (share R Y) (by omega)
  have hnn : 0 ≤ b := ht.nonnegative fun v => sum_nonneg fun d _ => part_nonneg (hY d) _ _
  rcases select H ht.inj with hp | ht'
  · obtain ⟨i,j,k,l,hd,X,W,hx,hw,hall⟩ := hp
    refine ⟨_,_, Seed.pair hx hw, ?_⟩
    rw [← share_total hR]
    refine (ht.pair hn hnn hd).trans ?_
    rw [le_sub_iff_add_le]
    have h := sum_le_sum (s := univ) (fun d _ =>
      pair_atom (hR d) (hY d) ht.inj hd hall W)
    simp only [share, covered, pathToll, mul_sum, ← sum_add_distrib]
    simpa only [sum_add_distrib, ← mul_sum] using h
  · obtain ⟨i,j,k,l,hd,X,W,Z,hx,hw,hz,hk,hi,hj,hfirst⟩ := ht'
    refine ⟨_,_, Seed.triple hx hw hz, ?_⟩
    rw [← share_total hR]
    refine (ht.triple hn hnn hd hfirst).trans ?_
    rw [le_sub_iff_add_le]
    have h := sum_le_sum (s := univ) (fun d _ =>
      triple_atom (hR d) (hY d) ht.inj hd
        (H.endpoints hx).1 (H.endpoints hw).1 (H.endpoints hz).1 hk hi hj)
    simp only [share, covered, pathToll]
    simpa only [sum_add_distrib, ← mul_sum, sum_ite_irrel, sum_const_zero] using h

/-- The extra 10⁻⁸ applies only to uncovered prices. This bound requires
only a nonnegative amount of removable toll. -/
theorem from_estimate {n : ℕ} {P A W μ removed tour : ℚ}
    (hp : 0 ≤ P) (ha : 0 ≤ A) (hr : 0 ≤ removed) (hm : 0 ≤ μ)
    (hc : μ + (3585 / 1000 + 1 / 100000000) ≤ 5664071 / 1000000)
    (hs : saving n P ≤ 3585 / 1000 * A - W)
    (he : tour ≤ W + μ * (P - removed) + (3585 / 1000 + 1 / 100000000) * (P - A)) :
    tour ≤ improved n * P := by
  unfold saving at hs
  unfold improved
  linarith only [mul_le_mul_of_nonneg_right hc hp, mul_nonneg hm hr, ha, hs, he]

/-- The large-instance coefficient follows from (22) for every permissible
two- or three-path closed seed. -/
theorem enlarged (H : Paths V) (hR : ∀ d, (R d).Nonempty) (hY : ∀ d, 0 ≤ Y d)
    (hn : 14 ≤ Fintype.card V) {μ : ℚ} (hm : 0 ≤ μ)
    (hc : μ + (3585 / 1000 + 1 / 100000000) ≤ 5664071 / 1000000)
    (c : DirectedMetric V) (r : V) (hp : ∀ x, TourFeasible x → (∑ d, Y d) ≤ price c.cost x)
    (build : ∀ S W, Seed H R Y S W → ∃ xs removed, Hamiltonian r r xs ∧ 0 ≤ removed ∧
      walkCost c.cost r xs r ≤ W + μ * ((∑ d, Y d) - removed) +
        (3585 / 1000 + 1 / 100000000) * ((∑ d, Y d) - covered R Y S)) :
    ∃ xs, Guarantee c r xs (improved (Fintype.card V)) := by
  obtain ⟨S,W,seed,hs⟩ := seed_saving H hR hY hn
  obtain ⟨xs,removed,hham,hr,he⟩ := build S W seed
  refine ⟨xs, hham, fun x hx => ?_⟩
  have ht := from_estimate (sum_nonneg (fun d _ => hY d))
    (covered_nonneg hY R S) hr hm hc hs he
  apply ht.trans (mul_le_mul_of_nonneg_left (hp x hx) ?_)
  have h : (14 : ℚ) ≤ Fintype.card V := by exact_mod_cast hn
  unfold improved
  rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < (Fintype.card V : ℚ))]
  linarith

end ATSP.Cover.Marks
