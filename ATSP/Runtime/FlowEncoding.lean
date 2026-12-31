/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The binary length of the actual min-cost instance -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)


open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow Cslib.WordRAM Cslib.Encoding

def wordBits (n m k : ℕ) := n + m + k*(m+1) + 2
def inputBound (n m k : ℕ) := (1+2*n*n+n)*(2*wordBits n m k + 1)

theorem signed_fit {z : ℤ} {b : ℕ} (h : z.natAbs ≤ 2^b) :
    Signed.encode z < 2^(b+2) := by
  have hh := Signed.encode_le_two_mul_add_one h
  have hp := Nat.one_le_pow b 2 (by decide)
  rw [pow_add,show (2:ℕ)^2 = 4 from rfl]
  omega

variable {C} {k n : ℕ} [DecidableEq U] (h : Bits C k) (p : U ⊕ E ≃ Fin n)

include h

theorem Bits.cap_entry (i j : Fin n) : (instanceOf C p).cap i j ≤ 2^k := by
  change subdivide C _ _ (p.symm i) (p.symm j) ≤ _
  cases p.symm i <;> cases p.symm j <;> simp only [subdivide] <;>
    first | exact Nat.zero_le _ | split <;> simp [h.capacity_le]

theorem Bits.cost_entry (i j : Fin n) :
    ((instanceOf C p).cost i j).natAbs ≤ 2^(k*(Fintype.card E+1)) := by
  change ((matrix C).cost (p.symm i) (p.symm j)).natAbs ≤ _
  cases p.symm i <;> cases p.symm j <;> first | exact Nat.zero_le _ | exact h.cost_le _

theorem Bits.balance_entry (i : Fin n) :
    ((instanceOf C p).balance i).natAbs ≤ 2^(Fintype.card E+k) := by
  change ((matrix C).balance (p.symm i)).natAbs ≤ _
  cases p.symm i <;> first | exact Nat.zero_le _ | exact h.supply_pow _

theorem Bits.word_fit (z : ℕ) (hz : z ∈ (instanceOf C p).encode) :
    z < 2^(wordBits n (Fintype.card E) k) := by
  unfold wordBits
  have hmk : k ≤ k*(Fintype.card E+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [CostFlowInstance.encode,List.mem_cons] at hz
  rcases hz with he|hz
  · change z = n at he
    subst z
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (show n ≤ n + Fintype.card E + k*(Fintype.card E+1) + 2 by omega))
  rw [List.mem_append,List.mem_append] at hz
  rcases hz with (hz|hz)|hz
  · obtain ⟨i,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact (h.cap_entry p i j).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · obtain ⟨i,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact (signed_fit (h.cost_entry p i j)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact (signed_fit (h.balance_entry p i)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem Bits.input_length :
    (encCostFlowInstance (instanceOf C p)).length ≤ inputBound n (Fintype.card E) k := by
  let L := (instanceOf C p).encode
  let b := wordBits n (Fintype.card E) k
  have hh : ∀ a ∈ L, 2 * (encNat a).length + 1 ≤ 2*b + 1 := fun a ha =>
    Nat.succ_le_succ (Nat.mul_le_mul_left 2
      (Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (h.word_fit p a ha)))
  rw [encCostFlowInstance_apply,Turing.MultiTapeTM.length_encList]
  apply le_trans (List.sum_le_sum (g := fun _ => 2*b + 1) hh)
  rw [List.map_const',List.sum_replicate,smul_eq_mul]
  unfold L
  rw [CostFlowInstance.length_encode]
  exact le_rfl

end ATSP.Runtime.Flow
