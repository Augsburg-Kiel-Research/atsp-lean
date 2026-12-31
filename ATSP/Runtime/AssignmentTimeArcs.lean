/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeSelector
public import ATSP.Runtime.EulerOutput

/-! # Exact multiplicities from the sequence of assignment arcs

Empty rounds after the active set reaches a singleton contribute no
edges. Each occurrence of a directed arc is retained for Euler traversal. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Halving
open ATSP.Machine Cover EulerStack

variable {m : ℕ} (c : DirectedMetric (Fin m)) (A : Finset (Fin m))

def advance : Finset (Fin m) :=
  if h : 2 ≤ A.card then representatives (order m).rank ((pick c).get A h) else ∅

def pairs (o : BoxLP.Order A) (σ : Equiv.Perm A) :=
  o.items.map fun i => (i.val,(σ i).val)

def edges : List (Fin m × Fin m) :=
  if h : 2 ≤ A.card then pairs A ((order m).restrict A) ((pick c).get A h) else []

def chain (k : ℕ) :=
  (List.range k).flatMap fun i => edges c ((advance c)^[i] A)

theorem tally_pairs (o : BoxLP.Order A) (σ : Equiv.Perm A) :
    tally (pairs A o σ) = Cover.arcs σ := by
  funext e
  have hh : o.items.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
    List.mem_toFinset.mpr (o.full i)
  rw [Cover.arcs,← hh,List.sum_toFinset _ o.nodup]
  unfold tally pairs
  generalize o.items = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.count_cons,List.map_cons,List.sum_cons,Nat.cast_add,ih]
    rw [add_comm]
    have he : i.val = e.1 ∧ (σ i).val = e.2 ↔ e.1 = i.val ∧ e.2 = (σ i).val :=
      and_congr eq_comm eq_comm
    simp only [beq_iff_eq,Prod.ext_iff,he,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem tally_chain (k : ℕ) :
    tally (chain c A k) = gather (order m).rank (pick c) k A := by
  induction k generalizing A with
  | zero => funext e; simp [chain,tally,gather]
  | succ k ih =>
    have he : chain c A (k+1) = edges c A ++ chain c (advance c A) k := by
      simp only [chain,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
        Function.iterate_zero_apply,Function.iterate_succ_apply]
    have ta (x y : List (Fin m × Fin m)) : tally (x ++ y) = tally x + tally y := by
      funext i; simp [tally]
    rw [he,ta,ih,gather]
    by_cases h : 2 ≤ A.card
    · simp [edges,h,tally_pairs,advance]
    · have h0 : gather (order m).rank (pick c) k ∅ = 0 := by
        cases k <;> simp [gather]
      have ht : tally ([] : List (Fin m × Fin m)) = 0 := by funext i; simp [tally]
      simp [edges,h,advance,h0,ht]

end ATSP.Runtime.Halving
