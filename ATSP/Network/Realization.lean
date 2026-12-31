/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Rounding
public import ATSP.Network.Lifting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Expanding a rounded network on true vertices

One label is a single column of the incidence matrix. The endpoints of
its expansion depend on the *integral* circulation. This permits a gate
to choose its entrance and departure at different locations. Only incident
ends at a conservation vertex must agree on their realized location.
-/

@[expose] public section
namespace ATSP.Network
open Finset Matrix Cslib.Matrix.TotalUnimodularity

variable {V : Type*} [DecidableEq V] [Fintype V] {n m : ℕ}

def visits : V → List V → Amount V
  | _, [] => 0
  | i, j :: l => Pi.single (i,j) 1 + visits j l

omit [Fintype V] in
theorem visits_integral (u : V) (l : List V) : Multiplicities (visits u l) := by
  induction l generalizing u with
  | nil => exact fun _ => ⟨0,by simp [visits]⟩
  | cons j l ih =>
    intro e
    obtain ⟨k,hk⟩ := ih j e
    by_cases h : e = (u,j)
    · exact ⟨1+k, by rw [visits,Pi.add_apply,hk]; simp [h]⟩
    · exact ⟨k,by simp [visits,hk,h]⟩

theorem visits_boundary (u : V) (l : List V) : Boundary u (finish u l) (visits u l) := by
  induction l generalizing u with
  | nil => intro i; by_cases hi : i = u <;> simp [visits, div, finish, hi]
  | cons j l ih =>
    intro i
    change Cslib.Algorithms.Lean.MaxFlow.realNetOut (visits u (j :: l)) i = _
    rw [visits, Cslib.Algorithms.Lean.MaxFlow.realNetOut_add,
      Cslib.Algorithms.Lean.MaxFlow.realNetOut_single]
    have he : Cslib.Algorithms.Lean.MaxFlow.realNetOut (visits j l) i = _ := ih j i
    rw [he, sub_add_sub_cancel, finish]

theorem visits_cost (c : V → V → ℚ) (u : V) (l : List V) :
    price c (visits u l) = charge c u l := by
  induction l generalizing u with
  | nil => simp [visits, charge, price]
  | cons j l ih =>
    simp only [visits, charge, price, Pi.add_apply, mul_add, sum_add_distrib]
    rw [← ih j]
    simp [price,Pi.single_apply,ite_and]

def sumWires (z : Fin n → ℚ) (p : Fin n → Amount V) : Amount V :=
  fun e => ∑ j, z j * p j e

omit [Fintype V] [DecidableEq V] in
theorem sumWires_integral {z : Fin n → ℚ} {p : Fin n → Amount V}
    (hz : ∀ j, ∃ k : ℕ, z j = k) (hp : ∀ j, Multiplicities (p j)) :
    Multiplicities (sumWires z p) := by
  intro e
  choose a ha using hz
  choose b hb using fun j => hp j e
  exact ⟨∑ j, a j * b j, by simp [sumWires,ha,hb]⟩

omit [DecidableEq V] in
theorem sumWires_div (z : Fin n → ℚ) (p : Fin n → Amount V) (i : V) :
    div (sumWires z p) i = ∑ j, z j * div (p j) i := by
  simp only [div, sumWires, mul_sub, mul_sum, sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset V)), sum_comm (s := (univ : Finset V))]

omit [DecidableEq V] in
theorem sumWires_cost (c : V → V → ℚ) (z : Fin n → ℚ) (p : Fin n → Amount V) :
    price c (sumWires z p) = (fun j => price c (p j)) ⬝ᵥ z := by
  rw [price,← Fintype.sum_prod_type' (f := fun i k => c i k * sumWires z p (i,k))]
  simp only [sumWires,mul_sum]
  rw [sum_comm]
  unfold dotProduct
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type,price,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
    (by ring)

variable {a : Fin n → Fin m × Fin m} {lo hi : Fin n → ℤ} {z : Fin n → ℚ}

theorem Feasible.tele (hf : Feasible a lo hi z) (π : Fin m → ℚ) :
    ∑ j, z j * (π (a j).1 - π (a j).2) = 0 := by
  let A := (digraphIncMatrix a).map (Int.cast : ℤ → ℚ)
  have he : A *ᵥ z = 0 := by
    funext i
    simpa using le_antisymm (hf.2 i).2 (hf.2 i).1
  have he' : π ᵥ* A = fun j => π (a j).1 - π (a j).2 := by
    funext j
    have step (i : Fin m) : A i j =
        (if i = (a j).1 then (1:ℚ) else 0) - (if i = (a j).2 then 1 else 0) := by
      by_cases h : (a j).1 = (a j).2
      · simp [A,digraphIncMatrix,h]
      by_cases h' : i = (a j).1
      · simp [A,digraphIncMatrix,h,h']
      · simp [A,digraphIncMatrix,h,h']; split <;> simp
    simp [vecMul,dotProduct,step,mul_sub,sum_sub_distrib]
  have h := congrArg (fun w => π ⬝ᵥ w) he
  simp only [dotProduct_mulVec,he',dotProduct_zero] at h
  exact (dotProduct_comm _ _).trans h

/-- Only used wires must have compatible endpoints. -/
theorem Feasible.expand (hf : Feasible a lo hi z) (site : Fin m → V) (p : Fin n → Amount V)
    (ht : ∀ j, z j ≠ 0 → Boundary (site (a j).1) (site (a j).2) (p j)) :
    ∀ i, div (sumWires z p) i = 0 := by
  intro i
  rw [sumWires_div,← hf.tele (fun k => if i = site k then 1 else 0)]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : z j = 0
  · simp [h]
  · rw [ht j h i]


def realize (a : Fin n → Fin m × Fin m) (z : Fin n → ℚ)
    (site : Fin m → V) (path : Fin n → List V) : Amount V :=
  sumWires z (fun j => visits (site (a j).1) (path j))

/-- The gate data supplied after rounding. Price is bounded on the entire
realization. This permits signed rebates and charging a moved walk once. -/
structure Expansion (c : DirectedMetric V) (a : Fin n → Fin m × Fin m) (z : Fin n → ℚ)
    (budget : ℚ) (site : Fin m → V) (path : Fin n → List V) (seed : Finset V) : Prop where
  ends : ∀ j, z j ≠ 0 → finish (site (a j).1) (path j) = site (a j).2
  cost : (fun j => charge c.cost (site (a j).1) (path j)) ⬝ᵥ z ≤ budget
  layers : Attachment.Layered (realize a z site path) seed

theorem Expansion.tour {c : DirectedMetric V} {budget : ℚ} {site : Fin m → V}
    {path : Fin n → List V} {seed : Finset V}
    (h : Expansion c a z budget site path seed) (hf : Feasible a lo hi z)
    (hz : ∀ j, ∃ k : ℕ, z j = k) (r : V) :
    ∃ ys, Hamiltonian r r ys ∧ Cslib.Algorithms.Lean.TSP.walkCost c.cost r ys r ≤ budget := by
  let p := fun j => visits (site (a j).1) (path j)
  have he : ∀ j, z j ≠ 0 → Boundary (site (a j).1) (site (a j).2) (p j) := by
    intro j hj
    rw [← h.ends j hj]
    exact visits_boundary _ _
  have hb : Boundary r r (sumWires z p) := by
    intro i
    rw [hf.expand site p he,sub_self]
  obtain ⟨ys,hy,hw⟩ := h.layers.hamiltonian
    (sumWires_integral (p := p) hz (fun _ => visits_integral _ _)) hb
  refine ⟨ys,hy,(hw c).trans ?_⟩
  simp only [realize,sumWires_cost,visits_cost]
  exact h.cost

/-- A fractional network with its finite labelled box and linear charges.
Dimensions are internal so different scales and orientations can be compared. -/
structure Plan (V : Type*) [DecidableEq V] [Fintype V] (c : DirectedMetric V) where
  m : ℕ
  n : ℕ
  arcs : Fin n → Fin m × Fin m
  lo : Fin n → ℤ
  hi : Fin n → ℤ
  nonneg : ∀ i, 0 ≤ lo i
  x : Fin n → ℚ
  weight : Fin n → ℚ
  fixed : ℚ
  flow : Feasible arcs lo hi x
  decode : ∀ z, Feasible arcs lo hi z → (∀ j, ∃ k : ℕ, z j = k) →
    ∃ site path seed, Expansion c arcs z (fixed + weight ⬝ᵥ z) site path seed

variable {c : DirectedMetric V}

def Plan.price (P : Plan V c) : ℚ := P.fixed + P.weight ⬝ᵥ P.x

theorem Plan.tour (P : Plan V c) (r : V) :
    ∃ ys, Hamiltonian r r ys ∧ Cslib.Algorithms.Lean.TSP.walkCost c.cost r ys r ≤ P.price := by
  obtain ⟨z,hz,hbound⟩ := round P.arcs P.lo P.hi P.weight P.x P.flow
  have hn : ∀ j, ∃ k : ℕ, (z j : ℚ) = k := by
    intro j
    have low : (P.lo j : ℚ) ≤ (z j : ℚ) := (hz.1 j).1
    have pos := (P.nonneg j).trans (show P.lo j ≤ z j by exact_mod_cast low)
    exact ⟨(z j).toNat, by exact_mod_cast (Int.toNat_of_nonneg pos).symm⟩
  obtain ⟨_,_,_,h⟩ := P.decode _ hz hn
  obtain ⟨ys,ha,le⟩ := h.tour hz hn r
  exact ⟨ys,ha,le.trans (add_le_add_right hbound _)⟩

end ATSP.Network
