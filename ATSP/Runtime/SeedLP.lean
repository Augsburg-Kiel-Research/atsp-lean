/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptimizeTariff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # The internal circulation in Proposition 3

Use a pair of rows per arc and a pair per vertex. A zero capacity
disables an exterior arc. The original costs serve as the objective
because the potential cancels for every feasible circulation.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.SeedLP
open Finset Matrix Optimize
open ATSP.Runtime.Compact (Bits)

abbrev Row (V : Type*) := (V × V) ⊕ (V × V) ⊕ V ⊕ V

variable {V : Type} [DecidableEq V] [Fintype V] {x : Amount V} {k : ℕ}

theorem size (V : Type) [Fintype V] :
    Fintype.card (Row V) = 2 * Fintype.card V ^ 2 + 2 * Fintype.card V := by
  simp only [Row,Fintype.card_sum,Fintype.card_prod]
  ring

def matrix (V : Type) [DecidableEq V] : Matrix (Row V) (V × V) ℚ :=
  Matrix.of <| Sum.elim (fun e => Pi.single e 1) <|
    Sum.elim (fun e => Pi.single e (-1)) <|
      Sum.elim (fun i e => Prices.incidence e i) (fun i e => -Prices.incidence e i)

def rhs (S : Finset V) (x : Amount V) : Row V → ℚ :=
  Sum.elim (fun e => if e.1 ∈ S ∧ e.2 ∈ S then x e else 0) 0

def Feasible (S : Finset V) (x u : Amount V) :=
  (∀ e, 0 ≤ u e) ∧ (∀ e, u e ≤ x e) ∧ (∀ v, div u v = 0) ∧
    ∀ e, 0 < u e → e.1 ∈ S ∧ e.2 ∈ S

omit [Fintype V] in
theorem matrix_bits (i : Row V) (e : V × V) : Bits (matrix V i e) 0 := by
  apply Bits.unit
  rcases i with i|i|i|i <;> simp only [matrix,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.single_apply, Prices.incidence] <;> split_ifs <;> simp

omit [Fintype V] in
theorem rhs_bits (S : Finset V) (h : ∀ e, Bits (x e) k) (i : Row V) :
    Bits (rhs S x i) k := by
  cases i with
  | inl e => exact Bits.ite (h e) (Bits.zero _)
  | inr _ => exact Bits.zero _

theorem feasible (S : Finset V) (hx : ∀ e, 0 ≤ x e) (u : Amount V) :
    matrix V *ᵥ u ≤ rhs S x ↔ Feasible S x u := by
  have eq (i : V) : (fun e => Prices.incidence e i) ⬝ᵥ u = div u i := by
    rw [dotProduct_comm]
    exact Prices.div_eq u i
  have eq' (i : V) : (fun e => -Prices.incidence e i) ⬝ᵥ u = -div u i := by
    change -(fun e => Prices.incidence e i) ⬝ᵥ u = _
    rw [neg_dotProduct,eq]
  simp only [Pi.le_def,Sum.forall,mulVec,matrix,rhs,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    single_dotProduct,one_mul,neg_one_mul,Pi.zero_apply,eq,eq',neg_nonpos]
  constructor
  · rintro ⟨le,nn,hi,lo⟩
    refine ⟨nn,fun e => (le e).trans ?_,fun v => le_antisymm (hi v) (lo v),fun e he => ?_⟩
    · split
      · exact le_rfl
      · exact hx e
    · by_contra hn
      simpa [hn,he.not_ge] using le e
  · rintro ⟨nn,le,bal,inside⟩
    refine ⟨fun e => ?_,nn,fun v => (bal v).le,fun v => (bal v).ge⟩
    split
    · exact le e
    · next hn => exact le_of_not_gt (fun he => hn (inside e he))

variable [BoxLP.Order V]

def run (solver : Solver) (S : Finset V) (x : Amount V) (c : DirectedMetric V) :=
  maximum solver (matrix V) (rhs S x) (Prices.arcCost c)
    (width x + width (Prices.arcCost c))

theorem solve {solver : Solver} (correct : Correct solver) (S : Finset V)
    (hx : ∀ e, 0 ≤ x e) (c : DirectedMetric V) :
    ∃ u, run solver S x c = some u ∧ Feasible S x u ∧
      ∀ w, Feasible S x w → price c.cost w ≤ price c.cost u := by
  have ok : ∃ w, matrix V *ᵥ w ≤ rhs S x := by
    refine ⟨0,(feasible S hx 0).mpr ⟨fun _ => le_rfl,hx,?_,?_⟩⟩ <;> simp [div]
  have bd : BddAbove ((Prices.arcCost c ⬝ᵥ ·) '' {v | matrix V *ᵥ v ≤ rhs S x}) := by
    refine ⟨Prices.arcCost c ⬝ᵥ x,Set.forall_mem_image.mpr fun v hv => ?_⟩
    exact sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (((feasible S hx v).mp hv).2.1 e) (c.nonneg _ _)
  let k := width x + width (Prices.arcCost c)
  obtain ⟨u,he,hu,ho⟩ := maximum_of_bounded (k := k) correct
    (fun i e => (matrix_bits i e).mono (Nat.zero_le _))
    (fun i => (rhs_bits S (width_bits x) i).mono (Nat.le_add_right _ _))
    (fun e => (width_bits (Prices.arcCost c) e).mono (Nat.le_add_left _ _)) ok bd
  refine ⟨u,he,(feasible S hx u).mp hu,fun w hw => ?_⟩
  rw [← Prices.arc_price,← Prices.arc_price]
  exact ho w ((feasible S hx w).mpr hw)

end ATSP.Runtime.SeedLP
