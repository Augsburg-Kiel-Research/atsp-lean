/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.TariffCorrespondence
public import ATSP.Machine.RuntimeMenu

/-! # The whole pricing LP on binary tapes

All indices used in the scans are generated from the matrix dimension.
The first solution and the metric are the only rational input tables.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 2400000
@[expose] public section
namespace ATSP.Runtime.Pricing
open ATSP.Machine
open Flat (Key)
open Turing.MultiTapeTM

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R}
    {n s t u v w : Ω → ℕ} {l c : Ω → List ℚ} {i j : Ω → Key}

theorem cols_time (hn : Runs e n) : Runs e (fun x => cols (n x)) := by
  refine (hn.call (Flat.pairs_time 0)).append ((hn.call (Flat.triples_time 1)).append ?_)
  exact hn.range.select (fun _ i => (2,0,0,i)) <|
    (Runs.const 2).pair ((Runs.const 0).pair ((Runs.const 0).pair Runs.slot))

theorem rows_time (hn : Runs e n) : Runs e (fun x => rows (n x)) :=
  (hn.call (Flat.pairs_time 0)).append ((hn.call (Flat.pairs_time 1)).append
    ((hn.call (Flat.pairs_time 2)).append ((hn.call (Flat.triples_time 3)).append
      ((hn.call (Flat.triples_time 4)).append ((hn.call (Flat.pairs_time 5)).append
        (.const [(6,0,0,0)]))))))

theorem val_time (hn : Runs e n) (hl : Runs e l) (hu : Runs e u) (hv : Runs e v) :
    Runs e (fun x => val (n x) (l x) (u x) (v x)) :=
  (hl.atIndex ((hu.times hn).plus hv)).getD (.const 0)

theorem ind_time (hu : Runs e u) (hv : Runs e v) :
    Runs e (fun x => ind (u x) (v x)) :=
  (hu.equal hv).branch (.const 1) (.const 0)

theorem unit_time (hj : Runs e j) (tag : ℕ) (hu : Runs e u) (hv : Runs e v)
    (hw : Runs e w) : Runs e (fun x => unitAt (j x) tag (u x) (v x) (w x)) :=
  (hj.equal ((Runs.const tag).pair (hu.pair (hv.pair hw)))).branch (.const 1) (.const 0)

theorem supported_time (hu : Runs e u) (hv : Runs e v) (hj : Runs e j) :
    Runs e (fun x => supported (u x) (v x) (j x)) :=
  (hj.fst.equal (.const 1)).branch
    (((hu.pair hv).equal (hj.snd.fst.pair hj.snd.snd.fst)).branch (.const 1) (.const 0))
    ((hj.fst.equal (.const 2)).branch
      ((ind_time hj.snd.snd.snd hu).sub (ind_time hj.snd.snd.snd hv)) (.const 0))

theorem last_time (hs : Runs e s) (ht : Runs e t) (hj : Runs e j) :
    Runs e (fun x => last (s x) (t x) (j x)) :=
  ((hj.fst.equal (.const 0)).branch (ind_time hj.snd.snd.fst hj.snd.snd.snd)
    ((hj.fst.equal (.const 1)).branch (.const 0)
      ((ind_time hj.snd.snd.snd hs).sub (ind_time hj.snd.snd.snd ht)))).neg

theorem coeff_time (hn : Runs e n) (hs : Runs e s) (ht : Runs e t)
    (hl : Runs e l) (hi : Runs e i) (hj : Runs e j) :
    Runs e (fun x => coeff (n x) (s x) (t x) (l x) (i x) (j x)) := by
  have a := hi.snd.fst
  have b := hi.snd.snd.fst
  have d := hi.snd.snd.snd
  have h := unit_time hj 0 (.const 0) b d
  have y := unit_time hj 1 a b d
  have inn := ((b.equal hs).disj (b.equal ht)).branch h (.const 0)
  have link := (h.sub (unit_time hj 0 (.const 0) a d)).sub y
  have test := (Runs.const 0).lt (val_time hn hl b d)
  have onArc := test.branch (supported_time b d hj) (.const 0)
  exact (hi.fst.equal (.const 0)).branch h.neg
    ((hi.fst.equal (.const 1)).branch (h.sub (unit_time hj 0 (.const 0) d d))
    ((hi.fst.equal (.const 2)).branch inn
    ((hi.fst.equal (.const 3)).branch y.neg
    ((hi.fst.equal (.const 4)).branch link
    ((hi.fst.equal (.const 5)).branch onArc (last_time hs ht hj))))))

theorem target_time (hn : Runs e n) (hj : Runs e j) :
    Runs e (fun x => target (n x) (j x)) :=
  ((hj.fst.equal (.const 0)).branch (hn.cast.add (.const 1))
    ((hj.fst.equal (.const 1)).branch (.const 1) (.const 0))).neg

theorem total_time (hn : Runs e n) (hc : Runs e c) (hl : Runs e l) :
    Runs e (fun x => total (n x) (c x) (l x)) := by
  refine ((hn.call (Flat.pairs_time 0)).select (fun x i =>
    val (n x) (c x) i.2.2.1 i.2.2.2 * val (n x) (l x) i.2.2.1 i.2.2.2) ?_).sum
  have p := Runs.slot (u := fun x => Flat.pairs 0 (n x)) (e := e)
  exact (val_time hn.capture hc.capture p.snd.snd.fst p.snd.snd.snd).mul
    (val_time hn.capture hl.capture p.snd.snd.fst p.snd.snd.snd)

theorem right_time (hn : Runs e n) (hc : Runs e c) (hl : Runs e l)
    {q : Ω → ℚ} (hq : Runs e q) (hi : Runs e i) :
    Runs e (fun x => right (n x) (c x) (l x) (q x) (i x)) := by
  have b := hi.snd.snd.fst
  have d := hi.snd.snd.snd
  have test := (Runs.const 0).lt (val_time hn hl b d)
  exact (hi.fst.equal (.const 5)).branch
    (test.branch (val_time hn hc b d) (.const 0))
    ((hi.fst.equal (.const 6)).branch hq.neg (.const 0))

theorem digits_time (hn : Runs e n) (hs : Runs e s) (ht : Runs e t)
    (hc : Runs e c) (hl : Runs e l) :
    Runs e (fun x => digits (n x) (s x) (t x) (c x) (l x)) := by
  have b := hn.range.select (fun x => balance (s x) (t x))
    ((ind_time Runs.slot hs.capture).sub (ind_time Runs.slot ht.capture))
  have k := hc.call Flat.width_time
  have m := hl.call Flat.width_time
  exact ((b.call Flat.width_time).plus
    (k.plus (((k.plus m).plus (.const 1)).times (hn.powN 2)))).plus hn

theorem equations_time (hn : Runs e n) (hs : Runs e s) (ht : Runs e t) (hl : Runs e l) :
    Runs e (fun x => (rows (n x)).map fun i =>
      (cols (n x)).map (coeff (n x) (s x) (t x) (l x) i)) := by
  refine (rows_time hn).select (fun x i =>
    (cols (n x)).map (coeff (n x) (s x) (t x) (l x) i)) ?_
  have hi := Runs.slot (u := fun x => rows (n x)) (e := e)
  refine ((cols_time hn).capture (l := fun x => rows (n x)) (a := fun _ i => i)).select (fun u => coeff (n u.w) (s u.w) (t u.w) (l u.w) u.item) ?_
  exact coeff_time hn.capture.capture hs.capture.capture ht.capture.capture hl.capture.capture
    hi.capture Runs.slot

theorem build_time : ComputableInPolyTime build code code := by
  have z := Runs.input (fun z : Data => z)
  have a := z.fst.fst.fst
  have b := z.fst.fst.snd.fst
  have d := z.fst.fst.snd.snd
  have g := z.fst.snd
  have y := z.snd
  have obj := (cols_time a).select (fun x => target x.1.1.1) (target_time a.capture Runs.slot)
  have rhs := (rows_time a).select
    (fun x => right x.1.1.1 x.1.2 x.2 (total x.1.1.1 x.1.2 x.2))
    (right_time a.capture g.capture y.capture (total_time a g y).capture Runs.slot)
  exact (((digits_time a b d g y).pair obj).pair
    ((equations_time a b d y).pair rhs)).realize

end ATSP.Runtime.Pricing
