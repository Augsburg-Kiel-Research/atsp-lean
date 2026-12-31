/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowData
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounding the matrix by the length of the labelled input -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)

open Cslib.WordRAM Cslib.Encoding

variable {m l : ℕ} (u : U ≃ Fin m) (a : E ≃ Fin l)

/-- Eight fields per arc. Lower and upper bounds are nonnegative, whereas
the toll is signed. Include the given fractional feasibility witness. -/
def arcRow (e : E) : List ℕ :=
  [(u (C.edge e).1).val,(u (C.edge e).2).val,
    (C.low e).natAbs,(C.high e).natAbs,Signed.encode (C.toll e).num,(C.toll e).den,
    Signed.encode (C.mass e).num,(C.mass e).den]

/-- A vertex list, including isolated vertices, followed by arcs in label order. -/
def sourceWords : List ℕ := m :: l :: ((List.finRange m).map Fin.val ++
  (List.finRange l).flatMap (fun j => arcRow C u (a.symm j)))

def sourceLength := (encList encNat (sourceWords C u a)).length

theorem source_words : (sourceWords C u a).length = m + l*8 + 2 := by
  simp [sourceWords,List.length_flatMap,arcRow,List.map_const',
    List.sum_replicate]

theorem source_size : m+l ≤ sourceLength C u a := by
  have hh := length_le_length_encList encNat (sourceWords C u a)
  rw [source_words] at hh
  unfold sourceLength
  omega

theorem source_entry (e : E) {x : ℕ} (hx : x ∈ arcRow C u e) :
    x ≤ 2^(sourceLength C u a) := by
  have hm : x ∈ sourceWords C u a := by
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨a e,List.mem_finRange _,by simpa using hx⟩
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun z => (encNat z).length) hm)
  have he := h.trans (Turing.MultiTapeTM.sum_length_le_length_encList encNat _)
  rw [encNat_apply,Nat.size_eq_bits_len] at he
  exact (Nat.size_le.mp he).le

theorem source_bits : Bits C (sourceLength C u a) := by
  constructor
  · intro e
    exact source_entry C u a e (by simp [arcRow])
  · intro e
    apply le_trans _ (source_entry C u a e (x := Signed.encode (C.toll e).num) (by simp [arcRow]))
    unfold Signed.encode
    split <;> omega
  · intro e
    exact source_entry C u a e (by simp [arcRow])

variable [DecidableEq U]

theorem source_bound :
    let L := sourceLength C u a
    (Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.encCostFlowInstance
      (instanceOf C (numbering u a))).length ≤ inputBound L L L := by
  have h := (source_bits C u a).input_length (numbering u a)
  rw [Fintype.card_congr a,Fintype.card_fin] at h
  have hn := source_size C u a
  have hl := (Nat.le_add_left _ _).trans hn
  apply h.trans
  unfold inputBound wordBits
  gcongr

end ATSP.Runtime.Flow
