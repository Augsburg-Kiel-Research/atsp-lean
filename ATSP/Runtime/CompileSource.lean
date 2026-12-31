/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowSource
public import ATSP.Runtime.CompactBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-! # Binary size of a stored circuit, including its fractional witness -/

@[expose] public section
namespace ATSP.Runtime.Compile
open Network Cslib.Encoding
open ATSP.Runtime.Compact (Bits)

variable {U E : Type*} [Fintype E] {m l w q : ℕ} {C : Circuit U E}
    (i : U ≃ Fin m) (j : E ≃ Fin l)

def sourceBound (m l w q : ℕ) := (m + l*8 + 2) * (2 * (m+l+w+q+2) + 1)

theorem fields_fit (hw : Flow.Bits C w) (hq : ∀ e, Bits (C.mass e) q)
    (z : ℕ) (hz : z ∈ Flow.sourceWords C i j) :
    z < 2^(m+l+w+q+2) := by
  have sm (r : ℕ) (hr : r ≤ m + l) : r < 2^(m+l+w+q+2) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have aw (r : ℕ) (hr : r ≤ 2^w) : r < 2^(m+l+w+q+2) :=
    hr.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have aq (r : ℕ) (hr : r ≤ 2^q) : r < 2^(m+l+w+q+2) :=
    hr.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [Flow.sourceWords,List.mem_cons,List.mem_cons,List.mem_append] at hz
  rcases hz with rfl|rfl|hz|hz
  · exact sm _ (Nat.le_add_right _ _)
  · exact sm _ (Nat.le_add_left _ _)
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact sm _ (v.isLt.le.trans (Nat.le_add_right _ _))
  obtain ⟨t,_,hz⟩ := List.mem_flatMap.mp hz
  let e := j.symm t
  change z ∈ Flow.arcRow C i e at hz
  simp only [Flow.arcRow,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sm _ ((i _).isLt.le.trans (Nat.le_add_right _ _))
  · exact sm _ ((i _).isLt.le.trans (Nat.le_add_right _ _))
  · exact aw _ (by have := C.low_nn e; have := hw.low_le e; omega)
  · exact aw _ (hw.high e)
  · exact (Flow.signed_fit (hw.num e)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact aw _ (hw.den e)
  · exact (Flow.signed_fit (hq e).1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · exact aq _ (hq e).2

theorem stored_length (hw : Flow.Bits C w) (hq : ∀ e, Bits (C.mass e) q) :
    Flow.sourceLength C i j ≤ sourceBound m l w q := by
  let L := Flow.sourceWords C i j
  let b := m+l+w+q+2
  have hh : ∀ z ∈ L, 2 * (encNat z).length + 1 ≤ 2*b + 1 := fun z hz =>
    Nat.succ_le_succ (Nat.mul_le_mul_left 2
      (Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow (fields_fit i j hw hq z hz)))
  rw [Flow.sourceLength,Turing.MultiTapeTM.length_encList]
  apply le_trans (List.sum_le_sum (g := fun _ => 2*b + 1) hh)
  rw [List.map_const',List.sum_replicate,smul_eq_mul]
  unfold L
  rw [Flow.source_words]
  exact le_rfl

end ATSP.Runtime.Compile
