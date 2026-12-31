/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxSize
public import ATSP.Runtime.OptimizeBatch
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Widths in the batch of subtree corrections

Each query uses the original regional flow. Consequently the entire
batch and every adjusted arc share one polynomial width bound without
iterating the bound for successive calls.
-/

set_option synthInstance.maxSize 16384
@[expose] public section
namespace ATSP.Runtime.Optimize
open Finset Deletion Compact
open BoxLP (Enumeration solver correct outputLength outputLength_mono)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {B T : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {n k : ℕ} {f : Fin n → Node x Y}

def blockLength (n k : ℕ) :=
  let r := n^3+3*n^2+n
  let c := 2*n^3+3*n^2
  outputLength (r+(r+c)) c k

theorem block_common (E : Enumeration) {p : Input V} {z : Col V → ℚ}
    (he : run (solver E) p = some z) :
    Bound.Common z (blockLength (Fintype.card V) (width p.rhs)) := by
  have hh := BoxLP.solver_common E
    (Bound.stack_bits (fun i j => (matrix_bits p i j).mono (Nat.zero_le (width p.rhs))))
    (Bound.right_bits (J := Col V) (width_bits p.rhs)) he
  rw [Fintype.card_sum (α := Row V) (β := Row V ⊕ Col V),
    Fintype.card_sum (α := Row V) (β := Col V),(size V).1,(size V).2] at hh
  exact hh

def responseLength (n k : ℕ) := blockLength n (rhsLength n (k+k+1)+1)

theorem response_common (E : Enumeration) (F : Control f T) (hx : ∀ a, Bits (x a) k)
    (hφ : ∀ i a, Bits (F.lower i a) k) {i : Fin n} (hi : i ∈ queries F) :
    Bound.Common (responses (solver E) F i) (responseLength (Fintype.card V) k) := by
  obtain ⟨z,he,_⟩ := run_spec (correct E) _ (one_query (mem_filter.mp hi).2).1
  rw [responses,ite_eq_left hi,he]
  exact (block_common E he).mono (outputLength_mono (response_width F hx hφ i))

theorem adjusted_bits (E : Enumeration) (F : Control f T) (hx : ∀ a, Bits (x a) k)
    (hφ : ∀ i a, Bits (F.lower i a) k) (i : Fin n) (a : Arc V) :
    Bits ((adjusted (solver E) (correct E) F).lower i a)
      (k+responseLength (Fintype.card V) k+1) :=
  (responses_spec (correct E) F).bits hx hφ
    (fun _ hi => (response_common E F hx hφ hi).bits) i a

open Turing.MultiTapeTM

/-- Total number of bits in all successful answer lists, counting
the actual queries and independent of the number of unqueried nodes. -/
theorem responses_size (E : Enumeration) (F : Control f T) (hx : ∀ a, Bits (x a) k)
    (hφ : ∀ i a, Bits (F.lower i a) k) :
    let v := Fintype.card V
    (∑ i ∈ queries F, (encList encRat ((E.order (Col V)).items.map
      (responses (solver E) F i))).length) ≤
      v * BoxLP.vectorLength (2*v^3 + 3*v^2) (responseLength v k) := by
  let L := BoxLP.vectorLength (Fintype.card (Col V)) (responseLength (Fintype.card V) k)
  have hh : (∑ i ∈ queries F, (encList encRat ((E.order (Col V)).items.map
      (responses (solver E) F i))).length) ≤ ∑ _i ∈ queries F, L :=
    sum_le_sum fun _ hi => BoxLP.vector_size (E.order (Col V)) (response_common E F hx hφ hi)
  rw [sum_const,smul_eq_mul] at hh
  have hn : (queries F).card ≤ Fintype.card V :=
    (Nat.le_add_right _ _).trans (query_count F)
  have hw := hh.trans (Nat.mul_le_mul_right L hn)
  unfold L at hw
  rw [(size V).2] at hw
  exact hw

end ATSP.Runtime.Optimize
