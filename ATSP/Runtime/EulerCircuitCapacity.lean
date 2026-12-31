/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerCircuitCuts
public import ATSP.Machine.Argmax

/-! # Exact capacities of all split wires, including fractional and zero mass -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine Pricing Reach Scaled Deletion Prices.Compact

open Network.Portions EulerStack

private theorem prev_eq (l : List ℚ) (t : ℚ) :
    let a := 0 :: l.filter (fun x => decide (x < t))
    ((a.argmax id).map id).getD 0 = prev l.toFinset t := by
  intro a
  have ha (x : ℚ) : x ∈ a ↔ x ∈ lower l.toFinset t := by simp [lower,a]
  cases he : a.argmax id with
  | none => exact absurd (List.argmax_eq_none.mp he) (List.cons_ne_nil _ _)
  | some i =>
    have hi : i ∈ a.argmax id := he
    change i = (lower _ _).max' _
    refine le_antisymm (Finset.le_max' _ _ ((ha i).mp (List.argmax_mem hi))) ?_
    apply Finset.max'_le
    exact fun j hj => List.le_of_mem_argmax ((ha j).mpr hj) hi

private theorem ceil_eq {q : ℚ} {n : ℕ} (h : q ≤ n) : copies n q = ⌈q⌉.toNat := by
  rw [Int.ceil_toNat,← copies_eq (Nat.ceil_le.mpr h)]
  unfold copies
  have a : (fun i : ℕ => decide ((i : ℚ) < q)) =
      (fun i : ℕ => decide ((i : ℚ) < (⌈q⌉₊ : ℚ))) := by
    funext i
    simp [Nat.lt_ceil]
  rw [a]

theorem amount_bound (z : Task) (a : z.net.Label) :
    z.net.line.amount a ≤ ((3 * Capacity.cap z.n : ℕ) : ℚ) := by
  have hx := z.bound a.1
  rw [Fintype.card_fin] at hx
  have hk : portion z.net.positions z.x a ≤ (Capacity.cap z.n : ℚ) := by
    unfold portion delta
    split
    · next h =>
        exact max_le (Nat.cast_nonneg _) ((sub_le_self _ (prev_nn _ _)).trans (h.trans hx))
    · exact Nat.cast_nonneg _
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul z.scale hk (portion_nn _ _ _) (by decide)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {z : Ω → Task}
    {a : ∀ t, (z t).net.Label} {d : Ω → ℚ}

theorem prev_time (h : Readable e z) (hd : Runs e d) :
    Runs e (fun t => prev (z t).net.positions (d t)) := by
  have xs := (Runs.const 0).cons ((positions_time h).keep
    (fun t x => decide (x < d t)) (Runs.slot.lt hd.capture))
  apply ((xs.records.maxRecord (fun _ => id) Runs.slot).getD (.const 0)).congr
  intro t
  exact (prev_eq _ _).trans (congrArg (fun s => prev s (d t)) (Ordered.positions_eq _ _ _))

theorem amount_time (h : Readable e z) (ha : Runs e (fun t => (z t).label (a t))) :
    Runs e (fun t => (z t).net.line.amount (a t)) := by
  have hx := flow_time (u := fun t => (a t).1.1) (v := fun t => (a t).1.2)
    h.graph ha.fst.fst ha.fst.snd
  exact h.scale.mul ((ha.snd.le hx).branch
    ((Runs.const 0).max (ha.snd.sub (prev_time h ha.snd))) (.const 0))

theorem ceiling_time (h : Readable e z) (ha : Runs e (fun t => (z t).label (a t))) :
    Runs e (fun t => (⌈(z t).net.line.amount (a t)⌉.toNat : ℚ)) := by
  have n := h.graph.fst
  have b : Runs e (fun t => 3 * Capacity.cap (z t).n) :=
    (Runs.const 3).times ((n.times n).plus n)
  exact (copies_time b (amount_time (a := a) h ha)).cast.congr
    fun t => congrArg (Nat.cast : ℕ → ℚ) (ceil_eq (amount_bound (z t) (a t)))

end ATSP.Runtime.EulerCircuit
