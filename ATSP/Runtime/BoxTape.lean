/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxReduce
public import ATSP.Runtime.Hom.Kernel
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr

/-! # The binary tape length of the actual homogeneous query -/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.BoxLP
open Finset Matrix Compact WTAP.Frontier Turing.MultiTapeTM

def tape (n m h : ℕ) := 2*n + 1 + m * (2*(n*(2*(h+2)+1))+1)

theorem integer_size {u : ℤ} {h : ℕ} (hu : |u| ≤ (2:ℤ)^h) :
    (encIntBin u).length ≤ h+2 := by
  rw [length_encIntBin]
  rw [← Int.natCast_natAbs] at hu
  have he : u.natAbs ≤ (2:ℕ)^h := by exact_mod_cast hu
  have hh : (2:ℕ)^h < 2^(h+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow h 2 (by decide)
    omega
  exact Nat.succ_le_succ (Nat.size_le.mpr (he.trans_lt hh))

theorem input_size {U W : Type} (cols : List U) (rows : List W) (M : U → W → ℤ)
    {h : ℕ} (hm : ∀ i j, |M i j| ≤ (2:ℤ)^h) :
    (Hom.dataEnc (Hom.encode cols rows M)).length ≤ tape cols.length rows.length h := by
  have row (j) : (encList encIntBin (cols.map fun i => M i j)).length ≤
      cols.length*(2*(h+2)+1) := by
    rw [← List.length_map (f := fun i => M i j) (as := cols)]
    apply length_encList_le
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact integer_size (hm i j)
  unfold Hom.dataEnc Hom.encode tape
  rw [length_encProd,encUnary_apply,List.length_replicate]
  refine Nat.add_le_add_left ?_ _
  have aux := length_encList_le (encList encIntBin)
    (rows.map fun j => cols.map fun i => M i j) (b := cols.length * (2*(h+2)+1)) (by
      intro r hr
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
      exact row j)
  rwa [List.length_map] at aux

def cost (m n k : ℕ) := tape (1 + (n + (n + m))) (n + m) (width m n k)

variable {I J : Type} [DecidableEq I] [DecidableEq J] {k : ℕ}
    [Fintype I] [Fintype J] {A : Matrix I J ℚ} {b : I → ℚ}

theorem query_size (cols : List (Col I J)) (rows : List (Row I J))
    (hn : cols.Nodup) (hr : rows.Nodup)
    (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k) :
    (Hom.dataEnc (Hom.encode cols rows (data A b k))).length ≤
      cost (Fintype.card I) (Fintype.card J) k := by
  refine (input_size cols rows _ (data_bits ha hb)).trans ?_
  have hc := hn.length_le_card
  have hd := hr.length_le_card
  simp only [Col,Row,Fintype.card_sum,Fintype.card_unit] at hc hd
  unfold cost tape
  gcongr

end ATSP.Runtime.BoxLP
