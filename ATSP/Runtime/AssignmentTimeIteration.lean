/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeRound
public import ATSP.Runtime.DPIteration
import Mathlib.Data.Nat.Log

/-! # A bounded active set at every step of the logarithmic assignment algorithm -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Halving
open ATSP.Machine

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n k : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))}

theorem log_time (hn : Runs e n) : Runs e (fun x => Nat.log 2 (n x)) :=
  ((DP.rounds_time hn).subN (.const 2)).congr fun _ =>
    by simp only [Reduction.rounds,Nat.add_sub_cancel,Nat.log2_eq_log_two]

theorem active_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hk : Runs e k) :
    HasSet e (fun x => DP.label (n x)) (fun x => (advance (c x))^[k x] Finset.univ) := by
  let a := fun x j => (advance (c x))^[j] Finset.univ
  let s := fun x j => pack (DP.label (n x)) (a x j)
  have size := hn.times (((Runs.const 2).times hn).plus (.const 1))
  refine hk.iter s (DP.full_set hn) ?_ size.bound ?_
  · have old : HasSet (iterInput e k s) (fun u => DP.label (n u.w)) (fun u => a u.w u.i) :=
      Runs.prev
    apply (advance_time hn.outer hc.outer old).congr
    intro u
    unfold s a
    rw [Function.iterate_succ_apply']
  · intro x j _
    apply bits_map
    · simpa only [ordered_length,Fintype.card_fin] using Finset.card_le_univ (a x j)
    · intro v _
      rw [bits_nat]
      exact v.isLt.le

theorem chain_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (hk : Runs e k) :
    Runs e (fun x => (chain (c x) Finset.univ (k x)).map (Prod.map Fin.val Fin.val)) := by
  apply (hk.range.selectMany
    (fun x i => (edges (c x) ((advance (c x))^[i] Finset.univ)).map (Prod.map Fin.val Fin.val))
    (edges_time hn.capture hc.capture (active_time hn.capture hc.capture .slot))).congr
  intro x
  rw [chain,List.map_flatMap]

end ATSP.Runtime.Halving
