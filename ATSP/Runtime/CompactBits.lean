/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.CompactPrograms
public import ATSP.Runtime.CompactCoefficients
import Mathlib.Data.Rat.Lemmas

/-! # Binary input lengths for the cut programs

Both the numerator magnitude and the denominator are controlled.
No common grid for different entries of the rational split is assumed.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset

def Bits (q : ℚ) (k : ℕ) := q.num.natAbs ≤ 2^k ∧ q.den ≤ 2^k

namespace Bits
variable {q r : ℚ} {k l : ℕ}

theorem mono (h : Bits q k) (hle : k ≤ l) : Bits q l := by
  have hp : (2:ℕ)^k ≤ 2^l := Nat.pow_le_pow_right (by decide) hle
  exact ⟨h.1.trans hp,h.2.trans hp⟩

theorem unit (h : q ∈ ({0,1,-1} : Finset ℚ)) : Bits q 0 := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> unfold Bits <;> decide

theorem zero (k : ℕ) : Bits 0 k := (unit (by simp)).mono (Nat.zero_le _)

theorem one : Bits 1 0 := by unfold Bits; decide

theorem ite {P : Prop} [Decidable P] (h : Bits q k) (g : Bits r k) :
    Bits (if P then q else r) k := by
  by_cases hp : P
  · rw [ite_eq_left hp]
    exact h
  · rw [ite_eq_right hp]
    exact g

theorem neg (h : Bits q k) : Bits (-q) k := by simpa [Bits] using h

theorem add (h : Bits q k) (g : Bits r l) : Bits (q+r) (k+l+1) := by
  constructor
  · rw [Rat.num_add,pow_succ,pow_add,mul_two]
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul h.1 g.2)
      ((Nat.mul_le_mul g.1 h.2).trans_eq (Nat.mul_comm _ _))
  · rw [Rat.den_add,pow_succ,pow_add,mul_two]
    exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul h.2 g.2).trans (Nat.le_add_right _ _))

theorem sub (h : Bits q k) (g : Bits r l) : Bits (q-r) (k+l+1) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem sum {I : Type*} (S : Finset I) (f : I → ℚ) (hf : ∀ i, Bits (f i) k) :
    Bits (∑ i ∈ S, f i) ((k+1)*S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi]
    exact ((hf i).add ih).mono (by rw [Nat.mul_succ]; omega)

end Bits

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem matrix_bits (p : Input V) (r : Row V) (j : Col V) :
    Bits (p.matrix r j) 0 := Bits.unit (p.matrix_unit _ _)

omit [Fintype V] [DecidableEq V] in
theorem objective_bits (c : DirectedMetric V) (hc : ∀ i j, Bits (c.cost i j) k) (j : Col V) :
    Bits (objective c j) k := by
  cases j with
  | inl e => exact hc _ _
  | inr _ => exact Bits.zero _

theorem initial_bits (B : Finset V) (d : V → ℚ) (hd : ∀ i, Bits (d i) 0) (r : Row V) :
    Bits ((initial B d).rhs r) 0 := by
  rcases r with i|e|e|a|a
  · exact hd _
  · simp [Input.rhs,initial,Bits.zero]
  · exact Bits.zero _
  · exact Bits.zero _
  · simp only [Input.rhs,Input.required,Sum.elim_inr,initial]
    exact Bits.ite (Bits.ite Bits.one (Bits.zero _)) (Bits.zero _)

theorem tour_bits (r : V) (i : Row V) : Bits ((tour r).rhs i) 0 :=
  initial_bits _ _ (fun _ => Bits.zero _) _

theorem path_bits (s t : V) (i : Row V) : Bits ((path s t).rhs i) 0 := by
  apply initial_bits
  intro v
  apply Bits.unit
  unfold Prices.terminals
  split_ifs <;> simp

def divLength (n k : ℕ) := (k+1)*n + (k+1)*n + 1
def exitLength (n k : ℕ) := ((k+1)*n+1)*n

omit [DecidableEq V] in
theorem div_bits (φ : Amount V) (hφ : ∀ e, Bits (φ e) k) (i : V) :
    Bits (div φ i) (divLength (Fintype.card V) k) := by
  have h := (Bits.sum univ (fun j => φ (i,j)) (fun _ => hφ _)).sub
    (Bits.sum univ (fun j => φ (j,i)) (fun _ => hφ _))
  rwa [card_univ] at h

theorem exit_bits (T : Finset V) (φ : Amount V) (hφ : ∀ e, Bits (φ e) k) :
    Bits (outgoing φ T) (exitLength (Fintype.card V) k) := by
  have h (i : V) : Bits (∑ j ∈ univ \ T, φ (i,j)) ((k+1)*Fintype.card V) :=
    (Bits.sum _ _ (fun _ => hφ _)).mono (Nat.mul_le_mul_left _ (card_le_univ _))
  exact (Bits.sum T _ h).mono (Nat.mul_le_mul_left _ (card_le_univ _))

def rhsLength (n k : ℕ) := k + divLength n k + exitLength n k + 1

theorem subtree_bits (T : Finset V) (x φ : Amount V) (hx : ∀ e, Bits (x e) k)
    (hφ : ∀ e, Bits (φ e) k) (r : Row V) :
    Bits ((subtree T x φ (1 - outgoing φ T)).rhs r) (rhsLength (Fintype.card V) k) := by
  have he := Bits.one.sub (exit_bits T φ hφ)
  rcases r with i|e|e|a|a
  · exact (div_bits φ hφ i).mono (by unfold rhsLength; omega)
  · simp only [Input.rhs,subtree,Sum.elim_inr,Sum.elim_inl]
    exact Bits.ite ((hφ e).mono (by unfold rhsLength; omega)) (Bits.zero _)
  · exact (hx e).mono (by unfold rhsLength; omega)
  · exact Bits.zero _
  · simp only [Input.rhs,Input.required,Sum.elim_inr,subtree]
    exact Bits.ite (Bits.ite (he.mono (by unfold rhsLength; omega)) (Bits.zero _)) (Bits.zero _)

end ATSP.Runtime.Compact
