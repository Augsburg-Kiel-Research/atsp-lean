/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Optimality
public import ATSP.Runtime.BoxOrder

/-! # Exact maximization by a single feasibility call

The feasibility oracle takes a bound on the numerator magnitudes and
denominators of the input. The combined primal and dual problem preserves
this bound. The optimizer returns none precisely when there is no maximizer,
which includes the unbounded and infeasible cases.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Optimize
open Matrix
open ATSP.Runtime.Compact (Bits)

abbrev Solver := ∀ (I J : Type) [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    [BoxLP.Order I] [BoxLP.Order J],
  Matrix I J ℚ → (I → ℚ) → ℕ → Option (J → ℚ)

def Correct (S : Solver) : Prop :=
  ∀ {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    [BoxLP.Order I] [BoxLP.Order J]
    {A : Matrix I J ℚ} {b : I → ℚ} {k : ℕ},
    (∀ i j, Bits (A i j) k) → (∀ i, Bits (b i) k) →
    (∃ x, S I J A b k = some x ∧ A *ᵥ x ≤ b) ∨
    (S I J A b k = none ∧ ¬ ∃ x, A *ᵥ x ≤ b)

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    [BoxLP.Order I] [BoxLP.Order J]
    {S : Solver} {A : Matrix I J ℚ} {b : I → ℚ} {c : J → ℚ} {k : ℕ}

def maximum (S : Solver) (A : Matrix I J ℚ) (b : I → ℚ) (c : J → ℚ) (k : ℕ) :
    Option (J → ℚ) :=
  (S _ _ (Optimality.matrix A b c) (Optimality.rhs b c) k).map Optimality.primal

variable (hS : Correct S) (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k)
    (hc : ∀ j, Bits (c j) k)

include hS ha hb in
theorem solve_of_feasible (hp : ∃ x, A *ᵥ x ≤ b) :
    ∃ x, S I J A b k = some x ∧ A *ᵥ x ≤ b :=
  (hS ha hb).resolve_right (fun h => h.2 hp)

include hS ha hb hc

theorem maximum_spec :
    (∃ x, maximum S A b c k = some x ∧ Optimality.Optimal A b c x) ∨
    (maximum S A b c k = none ∧ ¬∃ x, Optimality.Optimal A b c x) := by
  rcases hS (Optimality.matrix_bits ha hb hc) (Optimality.rhs_bits hb hc)
      with ⟨z,he,hz⟩|⟨he,hn⟩
  · exact .inl ⟨Optimality.primal z,by rw [maximum,he]; rfl,
      (Optimality.projection A b c _).mp ⟨z,hz,rfl⟩⟩
  · refine .inr ⟨by rw [maximum,he]; rfl,?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,hz,_⟩ := (Optimality.projection A b c x).mpr hx
    exact hn ⟨z,hz⟩

theorem maximum_of_optimal (ho : ∃ x, Optimality.Optimal A b c x) :
    ∃ x, maximum S A b c k = some x ∧ Optimality.Optimal A b c x :=
  (maximum_spec hS ha hb hc).resolve_right (fun h => h.2 ho)

theorem maximum_of_bounded (hp : ∃ x, A *ᵥ x ≤ b)
    (hbd : BddAbove ((c ⬝ᵥ ·) '' {v | A *ᵥ v ≤ b})) :
    ∃ x, maximum S A b c k = some x ∧ Optimality.Optimal A b c x := by
  obtain ⟨⟨z,hz⟩,read⟩ := Optimality.attained A b c hp hbd
  exact maximum_of_optimal hS ha hb hc ⟨_,read z hz⟩

end ATSP.Runtime.Optimize
