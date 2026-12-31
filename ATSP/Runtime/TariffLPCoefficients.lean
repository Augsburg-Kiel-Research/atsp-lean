/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TariffLP
public import ATSP.LP.Optima
import Mathlib.Tactic.Ring

/-! # Dimensions and coefficient sets of the compact pricing matrix -/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Prices.Compact.TariffLP
open Finset Matrix

theorem size (V : Type*) [Fintype V] :
    Fintype.card (Row V) = 2 * Fintype.card V ^ 3 + 4 * Fintype.card V ^ 2 + 1 ∧
    Fintype.card (Col V) = Fintype.card V ^ 3 + Fintype.card V ^ 2 + Fintype.card V := by
  simp only [Row,Col,Pair,Triple,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit]
  constructor <;> ring

theorem dense_size (V : Type*) [Fintype V] :
    Fintype.card (Row V × Col V) =
      let n := Fintype.card V
      2*n^6 + 6*n^5 + 6*n^4 + 5*n^3 + n^2 + n := by
  rw [Fintype.card_prod,(size V).1,(size V).2]
  dsimp only
  ring

variable {V : Type*} [DecidableEq V] {B : Finset V} {b : V → ℚ} {c x : Amount V}

theorem matrix_pattern (B : Finset V) (b : V → ℚ) (x : Amount V) (r : Row V) (j : Col V) :
    matrix B b x r j ∈ ({0,1,-1} : Finset ℚ) ∨ ∃ i, matrix B b x r j = -b i := by
  rcases r with a|a|a|a|a|e|u <;>
    simp only [matrix,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  · left
    rw [Pi.neg_apply,Pi.single_apply]
    split <;> simp
  · left
    rw [Pi.sub_apply,Pi.single_apply,Pi.single_apply]
    split_ifs <;> simp
  · left
    split
    · rw [Pi.single_apply]
      split <;> simp
    · simp
  · left
    rw [Pi.neg_apply,Pi.single_apply]
    split <;> simp
  · left
    rw [Pi.sub_apply,Pi.sub_apply,Pi.single_apply,Pi.single_apply,Pi.single_apply]
    by_cases h : j = cross a.2 a.1
    · subst j
      simp [cross,height]
    rw [ite_eq_right h,sub_zero]
    split_ifs <;> simp
  · left
    unfold support
    split
    · rcases j with p|q|v
      · simp
      · simp only [Sum.elim_inr,Sum.elim_inl]
        split <;> simp
      · simp only [Sum.elim_inr,incidence]
        split_ifs <;> simp
    · simp
  · rw [budget,Pi.neg_apply]
    rcases j with p|q|v
    · left
      simp only [Sum.elim_inl]
      split <;> simp
    · left; simp
    · exact .inr ⟨v,rfl⟩

theorem matrix_unit (B : Finset V) (hb : ∀ i, b i ∈ ({0,1,-1} : Finset ℚ))
    (x : Amount V) (r : Row V) (j : Col V) :
    matrix B b x r j ∈ ({0,1,-1} : Finset ℚ) := by
  rcases matrix_pattern B b x r j with h|⟨i,hi⟩
  · exact h
  have hh := hb i
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with h|h|h <;> simp [hi,h]

theorem tour_unit (r : V) (x : Amount V) (i : Row V) (j : Col V) :
    matrix {r} 0 x i j ∈ ({0,1,-1} : Finset ℚ) :=
  matrix_unit _ (fun _ => by simp) _ _ _

theorem path_unit (s t : V) (x : Amount V) (i : Row V) (j : Col V) :
    matrix {s,t} (terminals s t) x i j ∈ ({0,1,-1} : Finset ℚ) := by
  apply matrix_unit
  intro v
  unfold terminals
  split_ifs <;> simp

variable [Fintype V]

omit [DecidableEq V] in
theorem rhs_pattern (c x : Amount V) (r : Row V) :
    rhs c x r = 0 ∨ rhs c x r = -(c ⬝ᵥ x) ∨ ∃ e, rhs c x r = c e := by
  rcases r with a|a|a|a|a|e|u <;> try exact .inl rfl
  · simp only [rhs,Sum.elim_inl,Sum.elim_inr]
    split
    · exact .inr (.inr ⟨e,rfl⟩)
    · exact .inl rfl
  · exact .inr (.inl rfl)

omit [DecidableEq V] in
theorem objective_pattern (j : Col V) :
    objective V j ∈ ({0,-1,-((Fintype.card V:ℚ)+1)} : Finset ℚ) := by
  rcases j with p|q|v <;> simp [objective]

end ATSP.Prices.Compact.TariffLP
