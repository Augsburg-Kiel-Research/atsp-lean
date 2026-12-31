/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactMatrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Unit coefficients in the compact formulation

No cut or flow magnitude occurs in the coefficient matrix. Only
the right hand side and objective require rational input data.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact.Input
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] (p : Input V)

theorem flux_unit (idx : Arc V → Col V) (inj : Function.Injective idx)
    (i : V) (j : Col V) : flux idx i j ∈ ({0,1,-1} : Finset ℚ) := by
  simp only [flux,Finset.sum_apply]
  by_cases h : ∃ e, idx e = j
  · obtain ⟨e,rfl⟩ := h
    rw [sum_eq_single e]
    · rw [Pi.single_eq_same]
      unfold Prices.incidence
      split_ifs <;> simp
    · exact fun a _ ha => Pi.single_eq_of_ne (fun he => ha (inj he).symm) _
    · simp
  · rw [sum_eq_zero]
    · simp
    exact fun a _ => Pi.single_eq_of_ne (fun he => h ⟨a,he.symm⟩) _

theorem receipt_unit (t i : V) (j : Col V) : p.receipt t i j ∈ ({0,1,-1} : Finset ℚ) := by
  unfold receipt
  split
  · have h := flux_unit (flow t) (fun _ _ he => by simpa [flow] using he) i j
    rw [Pi.neg_apply]
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h|h <;> simp [h]
  · simp

theorem receipt_surplus (t i : V) : p.receipt t i (surplus t i) = 0 := by
  unfold receipt
  split <;> simp [flux,flow,surplus]

theorem matrix_unit (r : Row V) (j : Col V) :
    p.matrix r j ∈ ({0,1,-1} : Finset ℚ) := by
  rcases r with i|e|e|⟨t,e⟩|⟨t,i⟩
  · exact flux_unit arc (fun _ _ he => by simpa [arc] using he) i j
  · change (if p.lock e then Pi.single (arc e) (1:ℚ) else 0 : Col V → ℚ) j ∈ _
    split
    · rw [Pi.single_apply]
      split <;> simp
    · simp
  · change (Pi.single (cap e) (1:ℚ) + Pi.single (arc e) p.sign : Col V → ℚ) j ∈ _
    rw [Pi.add_apply,Pi.single_apply,Pi.single_apply]
    by_cases h : j = cap e
    · subst j
      simp [arc,cap]
    rw [ite_eq_right h]
    unfold sign
    split_ifs <;> simp
  · change (Pi.single (flow t e) (1:ℚ) + Pi.single (spare t e) 1 -
      Pi.single (cap e) 1 : Col V → ℚ) j ∈ _
    rw [Pi.sub_apply,Pi.add_apply,Pi.single_apply,Pi.single_apply,Pi.single_apply]
    by_cases h : j = flow t e
    · subst j
      simp [flow,spare,cap]
    rw [ite_eq_right h]
    by_cases k : j = spare t e
    · subst j
      simp [spare,cap]
    rw [ite_eq_right k]
    split <;> simp
  · change (p.receipt t i - Pi.single (surplus t i) 1 : Col V → ℚ) j ∈ _
    rw [Pi.sub_apply,Pi.single_apply]
    split
    · next he => subst j; simp [receipt_surplus]
    · rw [sub_zero]
      exact p.receipt_unit _ _ _

theorem dense_size (V : Type*) [Fintype V] :
    Fintype.card (Row V × Col V) =
      let n := Fintype.card V
      2*n^6 + 9*n^5 + 11*n^4 + 3*n^3 := by
  rw [Fintype.card_prod,(size V).1,(size V).2]
  dsimp only
  ring

end ATSP.Runtime.Compact.Input
