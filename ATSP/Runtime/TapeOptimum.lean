/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TapeMaxEq

/-! # Uniform binary optimization of signed rational linear objectives -/

@[expose] public section
namespace ATSP.Runtime.Tape
open Matrix Turing.MultiTapeTM BoxLP
open ATSP.Runtime.Compact (Bits)

def problemSize (m n k : ℕ) :=
  2 * (2*k + 1 + vectorLength n k) + 1 +
    (2 * (m * (2 * vectorLength n k + 1)) + 1 + vectorLength m k)

theorem problem_le {I J : Type} [Fintype I] [Fintype J] (r : Order I) (s : Order J)
    {A : Matrix I J ℚ} {b : I → ℚ} {c : J → ℚ} {k : ℕ}
    (ha : ∀ i j, Bits (A i j) k) (hb : ∀ i, Bits (b i) k) (hc : ∀ j, Bits (c j) k) :
    (programEnc (problem r s A b c k)).length ≤ problemSize (Fintype.card I) (Fintype.card J) k := by
  have hm := length_encList_le (encList encRat)
    (r.items.map fun i => s.items.map (A i)) (b := vectorLength s.items.length k) (by
      intro a hh
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
      exact vector_le s.items (ha i))
  rw [List.length_map] at hm
  have hv := vector_le r.items hb
  have hw := vector_le s.items hc
  simp only [programEnc,problem,rationalEnc,length_encProd,encUnary_apply,List.length_replicate,
    problemSize,← r.length,← s.length]
  omega

/-- A false flag means that no maximizing point exists. This includes
both an infeasible constraint set and an objective unbounded above. -/
theorem binary_optimizer :
    ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
      ∀ (I J : Type) [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
          [r : Order I] [s : Order J] {A : Matrix I J ℚ} {b : I → ℚ} {c : J → ℚ} {k : ℕ},
        (∀ i j, Bits (A i j) k) → (∀ i, Bits (b i) k) → (∀ j, Bits (c j) k) →
        let L := problemSize (Fintype.card I) (Fintype.card J) k
        let z := Optimize.maximum (solver standard) A b c k
        M.ComputesInTimeAndSpace (programEnc (problem r s A b c k)) (responseEnc (response s z))
          (ct * (L+1)^dt) (cs * (L+1)^ds) ∧
        ((∃ x, z = some x ∧ Optimality.Optimal A b c x) ∨
          (z = none ∧ ¬ ∃ x, Optimality.Optimal A b c x)) := by
  obtain ⟨t,s,ht,hs,q,S,hS,M,hM⟩ := maximize_time.exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,?_⟩
  intro I J _ _ _ _ r v A b c k ha hb hc
  have hw := hM (problem r v A b c k)
  rw [maximize_eq] at hw
  have he := Nat.succ_le_succ (problem_le r v ha hb hc)
  exact ⟨⟨hw.1,hw.2.1.mono ((hct _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he dt))),
      hw.2.2.mono ((hcs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he ds)))⟩,
    Optimize.maximum_spec (correct standard) ha hb hc⟩

end ATSP.Runtime.Tape
