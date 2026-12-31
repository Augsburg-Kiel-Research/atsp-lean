/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AssignmentTimeArcs

/-! # One halving round, including the comparison at both neighbors -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Halving
open ATSP.Machine Cover

variable {m : ℕ} (A : Finset (Fin m)) (σ : Equiv.Perm A)

def localMin (i : A) := decide (tag i < tag (σ i) ∧ tag i < tag (σ.symm i))

theorem reps_eq (o : BoxLP.Order A) :
    ((o.items.filter (localMin A σ)).map Subtype.val).toFinset =
      representatives (order m).rank σ := by
  ext j
  simp [representatives,minima,List.mem_filter,localMin,o.full,tag,order_rank]
  rfl

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {S : ∀ x, Finset (Fin (n x))}

theorem round_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ha : HasSet e (fun x => DP.label (n x)) S) (h : ∀ x, 2 ≤ (S x).card) :
    HasSet e (fun x => DP.label (n x)) (fun x => representatives (order (n x)).rank
      ((pick (c x)).get (S x) (h x))) ∧
    Runs e (fun x => (pairs (S x) ((order (n x)).restrict (S x))
      ((pick (c x)).get (S x) (h x))).map (Prod.map Fin.val Fin.val)) := by
  let l := fun x => ((order (n x)).restrict (S x)).items
  let f := fun x => (pick (c x)).get (S x) (h x)
  have ho : Scan e l (fun _ => tag) := order_time hn ha
  have t := Runs.item l e (fun _ => tag)
  have succ := successor_time (i := fun u : Cursor l => u.item) hn.capture hc.capture
    ha.capture (fun u => h u.w) t
  have pred := predecessor_time (i := fun u : Cursor l => u.item) hn.capture hc.capture
    ha.capture (fun u => h u.w) t
  constructor
  · have hs := ho.filter (fun x => localMin (S x) (f x)) ((t.ltN succ).conj (t.ltN pred))
    have ht := hs.mapTo (fun _ i => i.val) (fun _ => Fin.val) (Runs.item _ _ _)
    apply (ht.toSet (a := fun x => DP.label (n x))).congr
    intro x
    exact congrArg (pack _) (reps_eq _ _ _)
  · apply (ho.map (fun x i => (tag i,tag (f x i))) (t.pair succ)).congr
    intro x
    rw [pairs,List.map_map]
    rfl

theorem advance_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ha : HasSet e (fun x => DP.label (n x)) S) :
    HasSet e (fun x => DP.label (n x)) (fun x => advance (c x) (S x)) := by
  refine Runs.split ((Runs.const 2).leN ha.card) ?_ ?_
  · apply (round_time (hn.reindex Subtype.val) (hc.reindex Subtype.val)
      (ha.reindex Subtype.val) (fun u => u.property)).1.congr
    intro x
    simp [advance,x.property]
  · apply (Runs.const []).congr
    intro x
    simp [advance,x.property]

theorem edges_time (hn : Runs e n) (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ha : HasSet e (fun x => DP.label (n x)) S) :
    Runs e (fun x => (edges (c x) (S x)).map (Prod.map Fin.val Fin.val)) := by
  refine Runs.split ((Runs.const 2).leN ha.card) ?_ ?_
  · apply (round_time (hn.reindex Subtype.val) (hc.reindex Subtype.val)
      (ha.reindex Subtype.val) (fun u => u.property)).2.congr
    intro x
    simp [edges,x.property]
  · apply (Runs.const []).congr
    intro x
    simp [edges,x.property]

end ATSP.Runtime.Halving
