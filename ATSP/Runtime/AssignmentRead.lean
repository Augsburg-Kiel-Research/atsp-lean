/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Assignment
public import ATSP.Runtime.AssignmentReadRows
public import ATSP.Runtime.FlowInstance

/-! # Constructive minimum cycle cover from an optimal assignment flow -/

@[expose] public section
namespace ATSP.Runtime.Assignment
open Finset

variable {U : Type} [Fintype U] [DecidableEq U] {d : U → U → ℚ}
    {h : 2 ≤ Fintype.card U} {z : U ⊕ U × U → ℚ}

theorem row_single (hz : Flow.Optimal (circuit d h) z) (i : U) :
    single (fun j => z (.inr (i,j))) :=
  ⟨(decode hz.rounded).1 i,(decode hz.rounded).2.2.1 i⟩

theorem col_single (hz : Flow.Optimal (circuit d h) z) (j : U) :
    single (fun i => z (.inr (i,j))) :=
  ⟨(decode hz.rounded).2.1 j,fun i => (decode hz.rounded).2.2.1 i j⟩

variable (o : BoxLP.Order U) (hz : Flow.Optimal (circuit d h) z)

def permutation : Equiv.Perm U :=
  readMatrix o (fun i j => z (.inr (i,j))) (row_single hz) (col_single hz)

theorem selected (i : U) : z (.inr (i,permutation o hz i)) = 1 :=
  hit o (row_single hz i) i

theorem free (i : U) : permutation o hz i ≠ i := by
  intro hi
  have he := selected o hz i
  rw [hi,(decode hz.rounded).2.2.2 i] at he
  exact zero_ne_one he

theorem cost_eq :
    ∑ i, d i (permutation o hz i) = (circuit d h).bill z := by
  rw [bill d h z]
  exact read_cost o (a := fun i j => z (.inr (i,j))) (row_single hz) (col_single hz) d

theorem cheapest (σ : Equiv.Perm U) (hs : ∀ i, σ i ≠ i) :
    ∑ i, d i (permutation o hz i) ≤ ∑ i, d i (σ i) := by
  obtain ⟨w,hw,eq⟩ := encode d h σ hs
  rw [cost_eq o hz,← eq]
  exact hz.minimum w hw

end ATSP.Runtime.Assignment
