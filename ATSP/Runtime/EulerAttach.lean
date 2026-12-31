/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerMarks
public import ATSP.Runtime.EulerShortest

/-! # Machine time for connecting the compulsory visits of a gate -/

set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open Machine

variable {Ω : Type*} {R A : Type} [Code R] [Code A] [DecidableEq A] {e : Ω → R}
    {X C : Ω → Matrix A} {L D W : Ω → List A} {s t i j : Ω → A}
    {k : Ω → ℕ} {host : Ω → Bool}

theorem connect_time (hl : Runs e L) (hx : Runs e X) (hd : Runs e D) (hc : Runs e C)
    (hk : Runs e k) (hs : Runs e s) (ht : Runs e t) :
    Runs e (fun x => connect (L x) (X x) (D x) (C x) (k x) (s x) (t x)) :=
  (search_time hl hx hd hc hs ht hk).getD (.const [])

theorem patch_time (hl : Runs e L) (hx : Runs e X) (hd : Runs e D) (hc : Runs e C)
    (hk : Runs e k) (hs : Runs e s) (ht : Runs e t) (hw : Runs e W) :
    Runs e (fun x => patch (L x) (X x) (D x) (C x) (k x) (s x) (t x) (W x)) := by
  have stops := hw.reverse.dedup.reverse.append ht.single
  have pairs := (hs.cons stops).zip stops
  exact pairs.selectMany (fun x p => connect (L x) (X x) (D x) (C x) (k x) p.1 p.2)
    (connect_time hl.capture hx.capture hd.capture hc.capture hk.capture Runs.slot.fst Runs.slot.snd)

theorem link_time (hl : Runs e L) (hx : Runs e X) (hd : Runs e D) (hc : Runs e C)
    (hk : Runs e k) (hi : Runs e i) (hj : Runs e j) (hw : Runs e W)
    (hs : Runs e s) (ht : Runs e t) (hb : Runs e host) :
    Runs e (fun x => link (L x) (X x) (D x) (C x) (k x) (i x) (j x) (W x)
      (s x) (t x) (host x)) := by
  have left := connect_time hl hx hd hc hk hs hi
  have right := connect_time hl hx hd hc hk hj ht
  have direct := connect_time hl hx hd hc hk hs ht
  exact patch_time hl hx hd hc hk hs ht
    (hb.test.branch (left.append (hw.append right)) direct)

end ATSP.Runtime.EulerPaths
