/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptimizeTariff
public import ATSP.Local.History
import Mathlib.Tactic.Ring

/-! # Computing the two-rank split with a compact feasibility query

There are two box constraints per arc. Lower bounds are tight on
increasing arcs, upper bounds are zero on decreasing arcs, and a
divergence row is enabled at each still unvisited vertex in the region.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.SplitLP
open Finset Matrix Rank Deletion Optimize
open ATSP.Runtime.Compact (Bits)

abbrev Row (V : Type) := (V × V) ⊕ (V × V) ⊕ V

variable {V : Type} [DecidableEq V] [Fintype V] {x : Amount V}
    {N W S B : Finset V} {r : V → ℕ} {k : ℕ}

theorem size (V : Type) [Fintype V] :
    Fintype.card (Row V) = 2 * Fintype.card V ^ 2 + Fintype.card V := by
  simp only [Row,Fintype.card_sum,Fintype.card_prod]
  ring

def matrix (N : Finset V) : Matrix (Row V) (V × V) ℚ :=
  Matrix.of <| Sum.elim (fun e => Pi.single e 1) <|
    Sum.elim (fun e => Pi.single e (-1))
      (fun i e => if i ∈ N then -Prices.incidence e i else 0)

def rhs (r : V → ℕ) (x : Amount V) : Row V → ℚ :=
  Sum.elim (fun e => if r e.2 < r e.1 then 0 else x e)
    (Sum.elim (fun e => -(up r x e)) 0)

omit [Fintype V] in
theorem matrix_bits (i : Row V) (e : V × V) : Bits (matrix N i e) 0 := by
  apply Bits.unit
  rcases i with i|i|i <;> simp only [matrix,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.single_apply, Prices.incidence] <;> split_ifs <;> simp

omit [DecidableEq V] [Fintype V] in
theorem rhs_bits (r : V → ℕ) (h : ∀ e, Bits (x e) k) (i : Row V) : Bits (rhs r x i) k := by
  rcases i with e|e|i
  · exact Bits.ite (Bits.zero _) (h e)
  · exact (Bits.ite (P := r e.1 < r e.2) (h e) (Bits.zero _)).neg
  · exact Bits.zero _

theorem feasible (hx : ∀ e, 0 ≤ x e) (φ : Amount V) :
    matrix N *ᵥ φ ≤ rhs r x ↔ Split r N x φ := by
  have eq (i : V) :
      (fun e => if i ∈ N then -Prices.incidence e i else 0) ⬝ᵥ φ =
        if i ∈ N then -div φ i else 0 := by
    by_cases h : i ∈ N
    · simp only [h,ite_true]
      change -(fun e => Prices.incidence e i) ⬝ᵥ φ = _
      rw [neg_dotProduct,dotProduct_comm]
      exact congrArg Neg.neg (Prices.div_eq φ i)
    · simp [h,dotProduct]
  simp only [Pi.le_def,Sum.forall,mulVec,matrix,rhs,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    single_dotProduct,one_mul,neg_one_mul,Pi.zero_apply,eq,neg_le_neg_iff,up]
  constructor
  · rintro ⟨le,lo,hd⟩
    have low (e) : 0 ≤ φ e := le_trans (by split; exact hx e; exact le_rfl) (lo e)
    have high (e) : φ e ≤ x e := (le e).trans (by split; exact hx e; exact le_rfl)
    refine ⟨low,high,fun i j h => le_antisymm (high _) ?_,
      fun i j h => le_antisymm ?_ (low _),fun i hi => ?_⟩
    · simpa [h] using lo (i,j)
    · simpa [h] using le (i,j)
    · simpa [hi] using hd i
  · intro h
    refine ⟨fun e => ?_,fun e => ?_,fun i => ?_⟩
    · split
      · next a => exact (h.decreasing _ _ a).le
      · exact h.le e
    · split
      · next a => exact (h.increasing _ _ a).ge
      · exact h.nonneg e
    · split
      · next a => exact neg_nonpos.mpr (h.divergence i a)
      · exact le_rfl

variable [BoxLP.Order V]

def run (solver : Solver) (x : Amount V) (r : V → ℕ) (N : Finset V) :=
  solver _ _ (matrix N) (rhs r x) (width x)

variable {solver : Solver}

theorem solve (correct : Correct solver) (hx : TourFeasible x) (hr : Rank.Supports r N x) :
    ∃ φ, run solver x r N = some φ ∧ Split r N x φ := by
  obtain ⟨q,hq⟩ := exists_split hx hr
  obtain ⟨φ,he,hφ⟩ := solve_of_feasible correct
    (fun i e => (matrix_bits (N := N) i e).mono (Nat.zero_le _)) (rhs_bits r (width_bits x))
    ⟨q,(feasible hx.nonneg q).mpr hq⟩
  exact ⟨φ,he,(feasible hx.nonneg φ).mp hφ⟩

def atVisit (solver : Solver) (x : Amount V) (S W : Finset V) :=
  (run solver x (level W) (W \ S)).getD 0

theorem ready {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    (correct : Correct solver) (hx : TourFeasible x)
    (h : Prices.System 0 (Prices.arcCost c) x Y π) (S : Finset V) :
    Local.Ready x Y S (atVisit solver x S) := by
  intro W hw
  obtain ⟨φ,he,hφ⟩ := solve correct hx (support_region h hw)
  rw [atVisit,he]
  exact hφ

end ATSP.Runtime.SplitLP
