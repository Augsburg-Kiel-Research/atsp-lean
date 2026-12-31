/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowOutput
public import ATSP.Runtime.FlowWidth
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Concrete bounds and indexing from the input data -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)



def fieldMax (e : E) :=
  max (C.high e).natAbs (max (C.toll e).num.natAbs (C.toll e).den)

def inputBits := (univ.sup (fieldMax C)).log2 + 1

theorem data_bits : Bits C (inputBits C) := by
  have hh (e : E) : fieldMax C e ≤ 2^(inputBits C) :=
    (Finset.le_sup (f := fieldMax C) (mem_univ e)).trans Nat.lt_log2_self.le
  exact ⟨fun e => (le_max_left _ _).trans (hh e),
    fun e => (le_max_left _ _).trans ((le_max_right _ _).trans (hh e)),
    fun e => (le_max_right _ _).trans ((le_max_right _ _).trans (hh e))⟩

def numbering {m n : ℕ} (u : U ≃ Fin m) (e : E ≃ Fin n) : U ⊕ E ≃ Fin (m+n) :=
  (Equiv.sumCongr u e).trans finSumFinEquiv

def finNumbering (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv

variable [DecidableEq U] {m n : ℕ}

def compile (u : U ≃ Fin m) (e : E ≃ Fin n) := (instanceOf C (numbering u e)).encode

theorem compile_length (u : U ≃ Fin m) (e : E ≃ Fin n) :
    (compile C u e).length = 1+2*(m+n)*(m+n)+(m+n) :=
  (instanceOf C (numbering u e)).length_encode

theorem compile_bits (u : U ≃ Fin m) (e : E ≃ Fin n) :
    (Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.encCostFlowInstance
      (instanceOf C (numbering u e))).length ≤ inputBound (m+n) n (inputBits C) := by
  have h := (data_bits C).input_length (numbering u e)
  rwa [Fintype.card_congr e,Fintype.card_fin] at h

open Cslib.WordRAM Cslib.Encoding

def outputBound (n m k : ℕ) := (n*n+n+1) * (2 * machineWidth n m k + 1)

/-- The length of the returned list includes all potential coordinates. -/
theorem output_bits {B : Basis} {r b steps : ℕ} {a z : List ℕ} {P : Program B r}
    (hi : InputFits b a) (ho : ExecutesList b P (.init a) z steps) :
    (encList encNat z).length ≤ z.length * (2*b+1) := by
  obtain ⟨t,m,v,hr,_,he,_,_⟩ := ho
  have hh : ∀ x ∈ z, 2 * (encNat x).length + 1 ≤ 2*b + 1 := by
    intro x hx
    rw [← he,outputList,mem_readMemSlice_iff] at hx
    obtain ⟨i,_,rfl⟩ := hx
    exact Nat.succ_le_succ (Nat.mul_le_mul_left 2
      (Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow ((hr.bounded_init hi).2 _)))
  rw [Turing.MultiTapeTM.length_encList]
  apply le_trans (List.sum_le_sum (g := fun _ => 2*b + 1) hh)
  rw [List.map_const',List.sum_replicate,smul_eq_mul]

end ATSP.Runtime.Flow
