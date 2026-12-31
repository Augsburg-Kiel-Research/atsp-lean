/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeLength

/-! # Uniform time and space for signed rational LP feasibility

The machine works for all finite index types. Its input is a pair
of counters followed by the rational coefficient table and right
hand sides. Its output is a feasibility flag and the signed vector
in the requested order. The bound includes both conversions.
-/

@[expose] public section
namespace ATSP.Runtime.Tape
open Matrix
open ATSP.Runtime.Compact (Bits)

theorem binary_solver :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ (I J : Type) [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
          (r : BoxLP.Order I) (s : BoxLP.Order J) {A : Matrix I J ℚ} {b : I → ℚ} {k : ℕ},
        (∀ i j, Bits (A i j) k) → (∀ i, Bits (b i) k) →
        let L := size (Fintype.card I) (Fintype.card J) k
        let z := BoxLP.run r s A b k
        M.ComputesInTimeAndSpace (queryEnc (query r s A b k)) (responseEnc (response s z))
          (ct * (L+1)^dt) (cs * (L+1)^ds) ∧
        ((∃ x, z = some x ∧ A *ᵥ x ≤ b) ∨ (z = none ∧ ¬ ∃ x, A *ᵥ x ≤ b)) := by
  obtain ⟨t,s,ht,hs,q,S,hS,M,hM⟩ := solve_time.exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro I J _ _ _ _ r v A b k ha hb
  have hw := hM (query r v A b k)
  rw [solve_eq] at hw
  have he := Nat.succ_le_succ (query_le r v ha hb)
  exact ⟨⟨hw.1,hw.2.1.mono ((hct _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he dt))),
      hw.2.2.mono ((hcs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he ds)))⟩,
    BoxLP.run_spec r v ha hb⟩

end ATSP.Runtime.Tape
