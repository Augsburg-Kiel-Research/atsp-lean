/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Exterior
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two same-side costs (Lemma 16)

Take just one internal vertex in the exterior assignment. With two symbols
there is only one loopless permutation. Its cost separates into the two
arm lengths, so only the marginals are needed. Averaging over a second port
gives the same-side inequalities.
-/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V E F : Type*} [Fintype E] [Fintype F]

def Ports.mean (P : Ports V E) (g : V → ℚ) : ℚ := ∑ e, P.mass e * g (P.loc e)

theorem Ports.const (P : Ports V E) (k : ℚ) : P.mean (fun _ => k) = k := by
  rw [mean,← sum_mul,P.unit,one_mul]

theorem Ports.mono (P : Ports V E) {f g : V → ℚ} (h : ∀ i, f i ≤ g i) :
    P.mean f ≤ P.mean g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (P.nonneg _)

theorem Ports.add (P : Ports V E) (f g : V → ℚ) :
    P.mean (fun i => f i + g i) = P.mean f + P.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem Ports.sub (P : Ports V E) (f g : V → ℚ) :
    P.mean (fun i => f i - g i) = P.mean f - P.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem Ports.mul (P : Ports V E) (k : ℚ) (f : V → ℚ) :
    P.mean (fun i => k * f i) = k * P.mean f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def between (P : Ports V E) (Q : Ports V F) (w : V → V → ℚ) : ℚ :=
  P.mean (fun u => Q.mean (w u))

theorem between_comm (P : Ports V E) (Q : Ports V F) (w : V → V → ℚ) :
    between P Q w = Q.mean (fun v => P.mean (fun u => w u v)) := by
  simp only [between,Ports.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem between_nonneg (P : Ports V E) (Q : Ports V F) (d : DirectedMetric V) :
    0 ≤ between P Q d.cost :=
  sum_nonneg fun _ _ => mul_nonneg (P.nonneg _)
    (sum_nonneg fun _ _ => mul_nonneg (Q.nonneg _) (d.nonneg _ _))

theorem between_potential (P : Ports V E) (Q : Ports V F) (w : V → V → ℚ) (ψ : V → ℚ) :
    between P Q (fun u v => w u v + ψ v - ψ u) = between P Q w + Q.mean ψ - P.mean ψ := by
  simp only [between,Ports.sub,Ports.add,Ports.const]

theorem Coupling.add_cost {P : Ports V E} {Q : Ports V F} {r : E × F → ℚ}
    (h : Coupling P.mass Q.mass r) (f g : V → ℚ) :
    ∑ a, r a * (f (P.loc a.1) + g (Q.loc a.2)) = P.mean f + Q.mean g := by
  rw [Fintype.sum_prod_type,Ports.mean,Ports.mean]
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp only [← sum_mul,h.row]
  · rw [sum_comm]
    simp only [← sum_mul,h.col]

variable [Fintype V] [DecidableEq V]

/-- Every selected vertex can be connected in both directions in
expectation. Equation (30) follows by adding the two port half-prices. -/
theorem through_vertex (P : Ports V E) (Q : Ports V F) {x : Amount V}
    (hx : TourFeasible (closed P Q x)) (c : V → V → ℚ) (d : DirectedMetric V)
    (hc : ∀ i j, 0 < x (i,j) → d.cost i j ≤ c i j) (v : V) :
    P.mean (fun u => d.cost u v) + Q.mean (d.cost v) ≤ price c x := by
  let z : Fin 2 → V := fun _ => v
  obtain ⟨r,σ,hr,_,hσ,hcost⟩ := exterior_assignment P Q hx c d hc z (by decide)
  have he (a : E × F) : tourCost d z (P.loc a.1) (Q.loc a.2) (σ a) =
      d.cost (P.loc a.1) v + d.cost v (Q.loc a.2) := by
    have swap : ∀ π : Equiv.Perm (Fin 2), (∀ i, π i ≠ i) → π 0 = 1 ∧ π 1 = 0 := by
      intro π hp
      exact ⟨(show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) _ (hp 0),
        (show ∀ j : Fin 2, j ≠ 1 → j = 0 by decide) _ (hp 1)⟩
    obtain ⟨h0,h1⟩ := swap (σ a) (hσ a)
    rw [tourCost,Fin.sum_univ_two,h0,h1]; simp [transition,z]
  simp only [he] at hcost
  exact (Coupling.add_cost (P := P) (Q := Q) hr (fun u => d.cost u v) (d.cost v)).symm.trans_le
    hcost

/-- Average the common bound first at exits and then at entries. -/
theorem same_side (P : Ports V E) (Q : Ports V F) {x : Amount V}
    (hx : TourFeasible (closed P Q x)) (c : V → V → ℚ) (d : DirectedMetric V)
    (hc : ∀ i j, 0 < x (i,j) → d.cost i j ≤ c i j) :
    between Q Q d.cost + between P Q d.cost ≤ price c x ∧
    between P P d.cost + between P Q d.cost ≤ price c x := by
  have bound := through_vertex P Q hx c d hc
  constructor
  · rw [between_comm P Q,between,add_comm,← Ports.add]
    exact (Q.mono bound).trans_eq (Q.const _)
  · rw [between_comm P P,between,← Ports.add]
    exact (P.mono bound).trans_eq (P.const _)

end ATSP.Path
