/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptimizeTariff
public import ATSP.Runtime.BoundEquality
public import ATSP.Runtime.CompactBatch

/-! # Running the independent subtree programs

Each selected node produces one inequality system in the same fixed
dimensions. The solver receives the measured size of its right hand
side. Each block uses the original split for that region.
-/

set_option synthInstance.maxSize 16384

@[expose] public section
namespace ATSP.Runtime.Optimize
open Finset Matrix Deletion Compact

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {B T : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {S : Solver}

def run (S : Solver) (p : Input V) : Option (Col V → ℚ) :=
  S _ _ (Bound.stack p.matrix) (Bound.right p.rhs (Col V)) (width p.rhs)

theorem run_spec (hS : Correct S) (p : Input V) (hp : ∃ z, p.Feasible z) :
    ∃ z, run S p = some z ∧ p.Feasible z := by
  obtain ⟨z,hz⟩ := hp
  obtain ⟨u,he,hu⟩ := solve_of_feasible hS
    (Bound.stack_bits (fun i j => (matrix_bits p i j).mono (Nat.zero_le (width p.rhs))))
    (Bound.right_bits (width_bits p.rhs)) ⟨z,Bound.stack_iff.mpr hz⟩
  exact ⟨u,he,Bound.stack_iff.mp hu⟩

def responses (S : Solver) (F : Control f T) (i : Fin n) : Col V → ℚ :=
  if i ∈ queries F then (run S (request x (F.lower i) (f i).zone)).getD 0 else 0

theorem responses_spec (hS : Correct S) (F : Control f T) : Answers F (responses S F) := by
  intro i hi
  obtain ⟨u,he,hu⟩ := run_spec hS _ (one_query (mem_filter.mp hi).2).1
  rw [responses,ite_eq_left hi,he]
  exact hu

omit [BoxLP.Order V] in
theorem response_width {k : ℕ} (F : Control f T) (hx : ∀ a, Bits (x a) k)
    (hφ : ∀ i a, Bits (F.lower i a) k) (i : Fin n) :
    width (request x (F.lower i) (f i).zone).rhs ≤
      rhsLength (Fintype.card V) (k+k+1) + 1 :=
  width_bound (request_bits _ _ _ hx (hφ i))

def adjusted (S : Solver) (hS : Correct S) (F : Control f T) : Control f T :=
  (responses_spec hS F).control

theorem adjusted_spec (hS : Correct S) (F : Control f T) :
    let G := adjusted S hS F
    G.W = F.W ∧ Local.Stable G ∧ (∀ i, Local.Clear F i ↔ Local.Clear G i) ∧
      ∀ i, Local.Clear F i → Local.Boundary (f i).zone (F.lower i) (G.lower i) := by
  have h := responses_spec hS F
  exact ⟨rfl,h.stable,h.clear,fun _ hi a ha => (h.boundary hi a ha).symm⟩

end ATSP.Runtime.Optimize
