/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ReturnPlan
public import ATSP.Path.PathBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Return plans achieving the path charging estimates

Starting from the directed metric and two distinct terminals, produce the
optimal path relaxation, the two interval paths, all local tables and
distances, and two systems of actual return walks and boundary portions.
The theorem path_plans bounds their combined charging expression. A separate
network argument is required to realize those charges by a spanning walk.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices ReturnPlan

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {f g : V → ℚ} {L : Fin 2 → List V}

noncomputable def scaledCharge (C : Chain hx R) (T : Table x Y) (d : Metrics x)
    (π : V → ℚ) (P : ReturnPlan hx R) :=
  (2.00391259 + 3.807) * (∑ A, Y A) + (2.00391259 - 2) * (∑ v ∈ R, T.diameter v) -
    (π t - π s) - P.saving C Y d 2.807

noncomputable def doubleCharge (C : Chain hx R) (Y : Shore {s,t} → ℚ) (d : Metrics x)
    (π : V → ℚ) (P : ReturnPlan hx R) :=
  6 * (∑ A, Y A) - P.saving C Y d 3 - (π t - π s)

/-- Finite choice between the two directions and equal portions, followed
by comparison with the two joined sections at scale two. -/
theorem candidates (C : Chain hx R) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d f g) (hd : Internal Y d) (T : Table x Y) (pair : Pair x Y L) :
    ∃ P Q : ReturnPlan hx R,
      min (scaledCharge C T d π P) (doubleCharge C Y d π Q) ≤ 8.995130 * price c.cost x := by
  obtain ⟨b⟩ := backward_exists C Y d 2.807 g
  obtain ⟨a⟩ := forward_exists C Y d 2.807 f
  obtain ⟨M,hm⟩ := table_choice C peaks T hd H.nonneg (show (1:ℚ) ≤ 2.807 by norm_num)
  obtain ⟨Q,hq⟩ := joined_choice C hr H peaks hd T pair
  let B : ReturnPlan hx R := ⟨b.selected T,b.y,b.feasible⟩
  let A : ReturnPlan hx R := ⟨a.selected T,a.y,a.feasible⟩
  let P := better C Y d 2.807 M (better C Y d 2.807 B A)
  have he : P.saving C Y d 2.807 =
      max (M.saving C Y d 2.807) (max (B.saving C Y d 2.807) (A.saving C Y d 2.807)) := by
    unfold P
    rw [better_saving,better_saving]
  have hb : B.saving C Y d 2.807 ≤ P.saving C Y d 2.807 := by
    rw [he]; exact le_max_of_le_right (le_max_left _ _)
  have ha : A.saving C Y d 2.807 ≤ P.saving C Y d 2.807 := by
    rw [he]; exact le_max_of_le_right (le_max_right _ _)
  have ht := hm.trans (show M.saving C Y d 2.807 ≤ P.saving C Y d 2.807 by
    rw [he]; exact le_max_left _ _)
  have hboth := both_ways hr H peaks hd T b a (S := P.saving C Y d 2.807) hb ha
  dsimp only at hboth
  rw [← path_value H] at hboth
  refine ⟨P,Q,?_⟩
  rw [← path_value H]
  have hl := pair.lower H
  have hu := pair.covered H.nonneg
  have hn := sum_nonneg (s := univ) (fun A _ => H.nonneg A)
  have h₁ := min_le_left (scaledCharge C T d π P) (doubleCharge C Y d π Q)
  have h₂ := min_le_right (scaledCharge C T d π P) (doubleCharge C Y d π Q)
  have result := Certificate.PathBound.combine hn hl hu hboth
    (by unfold Certificate.PathBound.K Certificate.PathBound.B; linarith only [ht])
    (cost := min (scaledCharge C T d π P) (doubleCharge C Y d π Q))
    (by
      refine h₁.trans ?_
      unfold scaledCharge Certificate.PathBound.μ Certificate.PathBound.B
      linarith)
    (by
      refine h₂.trans ?_
      unfold doubleCharge
      linarith only [hq])
  linarith only [result]

/-- End-to-end selection of the return plans. The comparison is against
every feasible path relaxation, without positivity or normalization of its
objective value. -/
theorem path_plans (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ x, ∃ hx : PathFeasible s t x,
      (∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {s,t} → ℚ) (π : V → ℚ) (L : Fin 2 → List V)
        (R : Finset V) (C : Chain hx R) (d : Metrics x) (T : Table x Y)
        (P Q : ReturnPlan hx R),
        System (terminals s t) (arcCost c) x Y π ∧ Pair x Y L ∧
        Representatives x R ∧ Internal Y d ∧
        ∀ u, PathFeasible s t u →
          min (scaledCharge C T d π P) (doubleCharge C Y d π Q) ≤ 8.995130 * price c.cost u := by
  obtain ⟨x,hx,opt,Y,π,L,H,_,_,pair,_⟩ := two_paths c hst
  obtain ⟨R,hr⟩ := representatives x
  obtain ⟨C⟩ := chain_exists hr hx
  obtain ⟨d,hd⟩ := internal_metrics x H.nonneg
  obtain ⟨T⟩ := table_exists H
  obtain ⟨f,g,peaks⟩ := peaks_exist hx d
  obtain ⟨P,Q,hp⟩ := candidates C hr H peaks hd T pair
  exact ⟨x,hx,opt,Y,π,L,R,C,d,T,P,Q,H,pair,hr,hd,fun u hu =>
    hp.trans (mul_le_mul_of_nonneg_left (opt u hu) (by norm_num))⟩

end ATSP.Path
