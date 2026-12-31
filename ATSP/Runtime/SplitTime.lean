/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SplitRows

/-! # Constructing and solving the split LP on tapes -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.SplitLP
open ATSP.Machine Pricing Reach BoxLP
open Flat (Key arcs)

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n i : Ω → ℕ}
    {l : Ω → List ℚ} {w u : Ω → List ℕ} {a b : Ω → Key}
    {x : ∀ t, Amount (Fin (n t))} {W S : ∀ t, Finset (Fin (n t))}

theorem keys_time (hn : Runs e n) : Runs e (fun t => keys (n t)) := by
  refine (hn.call (Flat.pairs_time 0)).append ((hn.call (Flat.pairs_time 1)).append ?_)
  exact hn.range.select (fun _ i => (2,0,0,i)) <|
    (Runs.const 2).pair ((Runs.const 0).pair ((Runs.const 0).pair Runs.slot))

theorem coefficient_time (hu : Runs e u) (ha : Runs e a) (hb : Runs e b) :
    Runs e (fun t => coefficient (u t) (a t) (b t)) := by
  have v := ha.snd.snd.snd
  have c := unit_time hb 0 (.const 0) ha.snd.snd.fst v
  exact (ha.fst.equal (.const 0)).branch c ((ha.fst.equal (.const 1)).branch c.neg
    ((hu.member v).branch ((ind_time v hb.snd.snd.fst).sub
      (ind_time v hb.snd.snd.snd)).neg (.const 0)))

theorem rank_time (hw : Runs e w) (hi : Runs e i) :
    Runs e (fun t => rankOf (w t) (i t)) :=
  (hw.member hi).branch (.const 1) (.const 0)

theorem limit_time (hn : Runs e n) (hl : Runs e l) (hw : Runs e w) (ha : Runs e a) :
    Runs e (fun t => limit (n t) (l t) (w t) (a t)) := by
  have i := ha.snd.snd.fst
  have j := ha.snd.snd.snd
  have hi := rank_time hw i
  have hj := rank_time hw j
  have y := val_time hn hl i j
  exact (ha.fst.equal (.const 0)).branch ((hj.ltN hi).branch (.const 0) y)
    ((ha.fst.equal (.const 1)).branch ((hi.ltN hj).branch y (.const 0)).neg (.const 0))

theorem request_time (hn : Runs e n) (hl : Runs e l) (hw : Runs e w) (hu : Runs e u) :
    Runs e (fun t => request (n t) (l t) (w t) (u t)) := by
  have r := keys_time hn
  have c := hn.call Flat.arcs_time
  have rhs := r.select (fun t => limit (n t) (l t) (w t))
    (limit_time hn.capture hl.capture hw.capture Runs.slot)
  refine (c.count.pair (hl.call Flat.width_time)).pair (Runs.pair ?_ rhs)
  refine r.select (fun t a => (arcs (n t)).map (coefficient (u t) a)) ?_
  have hi := Runs.slot (u := fun t => keys (n t)) (e := e)
  refine (c.capture (l := fun t => keys (n t)) (a := fun _ i => i)).select
    (fun z => coefficient (u z.w) z.item) ?_
  exact coefficient_time hu.capture.capture hi.capture Runs.slot

/-- The failed-query branch agrees with the functional fallback even for
a region that has not yet been reached. -/
theorem atVisit_time (hx : HasGraph e x) (hw : HasVertices e W) (hs : HasVertices e S) :
    HasGraph e (fun t => atVisit (solver standard) (x t) (S t) (W t)) := by
  have ans := (request_time hx.fst hx.snd hw (hw.diff hs)).call Tape.solve_time
  refine hx.fst.pair ?_
  have z := hx.snd.select (fun _ _ => (0 : ℚ)) (.const 0)
  apply (ans.fst.test.branch ans.snd z).congr
  intro t
  dsimp only
  rw [result_eq]
  unfold atVisit
  cases run (solver standard) (x t) (Deletion.level (W t)) (W t \ S t) with
  | none => simp only [Tape.response,Bool.false_eq_true,ite_false,Option.getD_none,Flat.vector,List.map_map]; rfl
  | some y => rfl

end ATSP.Runtime.SplitLP
