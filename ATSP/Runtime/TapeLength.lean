/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeLP

/-! # The binary size of a rational feasibility request -/

@[expose] public section
namespace ATSP.Runtime.Tape
open Turing.MultiTapeTM BoxLP
open ATSP.Runtime.Compact (Bits)

variable {I J : Type} {k : ℕ}

theorem vector_le (l : List I) {v : I → ℚ} (h : ∀ i, Bits (v i) k) :
    (encList encRat (l.map v)).length ≤ vectorLength l.length k := by
  have hh := length_encList_le encRat (l.map v) (b := ratLength k) (by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact rat_size (h i))
  rwa [List.length_map] at hh

def size (m n k : ℕ) :=
  2 * (2*n + 1 + k) + 1 + (2 * (m * (2 * vectorLength n k + 1)) + 1 + vectorLength m k)

theorem query_le [Fintype I] [Fintype J] (r : Order I) (s : Order J)
    {A : Matrix I J ℚ} {b : I → ℚ}
    (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k) :
    (queryEnc (query r s A b k)).length ≤ size (Fintype.card I) (Fintype.card J) k := by
  have hm := length_encList_le (encList encRat)
    (r.items.map fun i => s.items.map (A i)) (b := vectorLength s.items.length k) (by
      intro a hh
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
      exact vector_le s.items (ha i))
  rw [List.length_map] at hm
  have hv := vector_le r.items hb
  simp only [queryEnc,query,rationalEnc,length_encProd,encUnary_apply,List.length_replicate,
    size,← r.length,← s.length]
  omega

end ATSP.Runtime.Tape
