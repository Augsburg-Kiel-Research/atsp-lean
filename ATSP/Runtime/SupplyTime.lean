/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SupplyRows

/-! # Binary running time of the pivot and seed optimizations -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.SupplyTape
open ATSP.Machine Pricing Reach BoxLP
open Flat (Key arcs)
open SplitLP (arcOrder)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n i : Ω → ℕ}
    {l : Ω → List ℚ} {u : Ω → List ℕ} {a b : Ω → Key}
    {x : ∀ t, Amount (Fin (n t))} {T : ∀ t, Finset (Fin (n t))}
    {v : ∀ t, Fin (n t)} {c : ∀ t, DirectedMetric (Fin (n t))}

theorem keys_time (hn : Runs e n) : Runs e (fun t => keys (n t)) := by
  refine (hn.call (Flat.pairs_time 0)).append ((hn.call (Flat.pairs_time 1)).append ?_)
  refine (hn.range.select (fun _ i => (2,0,0,i)) ?_).append
    (hn.range.select (fun _ i => (3,0,0,i)) ?_)
  · exact (Runs.const 2).pair ((Runs.const 0).pair ((Runs.const 0).pair Runs.slot))
  · exact (Runs.const 3).pair ((Runs.const 0).pair ((Runs.const 0).pair Runs.slot))

theorem coefficient_time (hu : Runs e u) (ha : Runs e a) (hb : Runs e b) :
    Runs e (fun t => coefficient (u t) (a t) (b t)) := by
  have v := ha.snd.snd.snd
  have c := unit_time hb 0 (.const 0) ha.snd.snd.fst v
  have d := (ind_time v hb.snd.snd.fst).sub (ind_time v hb.snd.snd.snd)
  exact (ha.fst.equal (.const 0)).branch c ((ha.fst.equal (.const 1)).branch c.neg
    ((hu.member v).branch ((ha.fst.equal (.const 2)).branch d d.neg) (.const 0)))

theorem rows_time (hn : Runs e n) (hu : Runs e u) : Runs e (fun t => rows (n t) (u t)) := by
  refine (keys_time hn).select (fun t a => (arcs (n t)).map (coefficient (u t) a)) ?_
  have hi := Runs.slot (u := fun t => keys (n t)) (e := e)
  refine ((hn.call Flat.arcs_time).capture (l := fun t => keys (n t)) (a := fun _ i => i)).select
    (fun z => coefficient (u z.w) z.item) ?_
  exact coefficient_time hu.capture.capture hi.capture Runs.slot

theorem pivotLimit_time (hn : Runs e n) (hl : Runs e l) (hi : Runs e i) (ha : Runs e a) :
    Runs e (fun t => pivotLimit (n t) (l t) (i t) (a t)) := by
  have j := ha.snd.snd.snd
  have y := val_time hn hl ha.snd.snd.fst j
  exact (ha.fst.equal (.const 0)).branch y ((ha.fst.equal (.const 1)).branch (.const 0)
    ((j.equal hi).branch ((ha.fst.equal (.const 2)).branch (.const (-1)) (.const 1)) (.const 0)))

theorem seedLimit_time (hn : Runs e n) (hl : Runs e l) (hu : Runs e u) (ha : Runs e a) :
    Runs e (fun t => seedLimit (n t) (l t) (u t) (a t)) := by
  have i := ha.snd.snd.fst
  have j := ha.snd.snd.snd
  exact ((ha.fst.equal (.const 0)).conj ((hu.member i).conj (hu.member j))).branch
    (val_time hn hl i j) (.const 0)

theorem pivot_time (hx : HasGraph e x) (ht : HasVertices e T)
    (hv : Runs e (fun t => (v t).val)) :
    Runs e (fun t => Tape.response (arcOrder (n t))
      (Pivot.run (solver standard) (x t) (T t) (v t))) := by
  have hn : Runs e n := hx.fst
  have rhs := (keys_time hn).select (fun t => pivotLimit (n t) (Flat.vector (x t)) (v t).val)
    (pivotLimit_time hn.capture hx.snd.capture hv.capture Runs.slot)
  have z : Runs e (fun t => pivot (n t) (Flat.vector (x t)) (pack (vertex (n t)) (T t)) (v t).val) :=
    ((hn.call Flat.arcs_time).count.pair (hx.snd.call Flat.width_time)).pair
      ((rows_time hn ht).pair rhs)
  exact (z.call Tape.solve_time).congr fun t => pivot_result (x t) (T t) (v t)

theorem seed_time (hx : HasGraph e x) (ht : HasVertices e T)
    (hc : Runs e (fun t => MetricTape.entries (c t))) :
    Runs e (fun t => Tape.response (arcOrder (n t))
      (SeedLP.run (solver standard) (T t) (x t) (c t))) := by
  have hn : Runs e n := hx.fst
  have rhs := (keys_time hn).select
    (fun t => seedLimit (n t) (Flat.vector (x t)) (pack (vertex (n t)) (T t)))
    (seedLimit_time hn.capture hx.snd.capture ht.capture Runs.slot)
  have z : Runs e (fun t => seed (n t) (Flat.vector (x t)) (pack (vertex (n t)) (T t))
      (MetricTape.entries (c t))) :=
    (((hx.snd.call Flat.width_time).plus (hc.call Flat.width_time)).pair hc).pair
      ((rows_time hn hn.range).pair rhs)
  exact (z.call Tape.maximize_time).congr fun t => seed_result (x t) (T t) (c t)

end ATSP.Runtime.SupplyTape
