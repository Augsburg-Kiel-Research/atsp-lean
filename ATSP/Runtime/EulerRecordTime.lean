/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerRecord

/-! # Binary polynomial time from wire and gate records to a tour -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1500000
@[expose] public section
namespace ATSP.Runtime.EulerRecord
open EulerPaths EulerStack ATSP.Machine Turing.MultiTapeTM

variable {J R : Type} [Code J] [Code R] {Ω : Type*} {e : Ω → R}
    {ctx : Ω → NetworkData} {r : Ω → ℕ} {ins outs : Ω → List (WireEnd J ℕ)}
    {s : Ω → Seed} {ws : Ω → List (Wire J)} {gs : Ω → List (Gate J)}
    {g : Ω → Gate J} {w : Ω → Wire J} {h : Ω → Host J}

theorem into_time (hw : Runs e w) : Runs e (fun x => into (w x)) :=
  hw.fst.fst.snd.pair (hw.fst.snd.pair hw.snd.fst.snd)

theorem out_time (hw : Runs e w) : Runs e (fun x => out (w x)) :=
  hw.fst.fst.fst.pair (hw.fst.snd.pair hw.snd.fst.fst)

theorem plain_time (hw : Runs e w) : Runs e (fun x => plain (w x)) :=
  hw.fst.snd.pair (hw.snd.fst.fst.pair
    (hw.snd.snd.test.branch hw.snd.fst.snd.single (.const [])))

theorem host_time (hh : Runs e h) : Runs e (fun x => selectHost (h x)) :=
  (hh.snd.fst.and (hh.snd.snd.equal (.const 0)).compl).test.branch hh.fst.fst hh.fst.snd

variable [DecidableEq J]

theorem render_time (hc : Runs e ctx) (hr : Runs e r) (hi : Runs e ins)
    (ho : Runs e outs) (hg : Runs e g) :
    Runs e (fun x => render (ctx x) (r x) (ins x) (outs x) (g x)) := by
  have st := endpoint_time hr hg.fst.fst hi
  have en := endpoint_time hr hg.fst.fst ho
  have leg := hg.snd.fst.snd
  exact hg.fst.snd.pair (st.pair (link_time hc.fst.snd
    (primal_time hc.fst.fst hc.snd.fst) hg.snd.fst.fst
    (toll_grid_time hc.fst.fst hc.snd.snd) hc.fst.fst
    leg.fst leg.snd.fst leg.snd.snd st en (hg.fst.fst.equal (host_time hg.snd.snd))))

theorem assemble_time (hc : Runs e ctx) (hs : Runs e s)
    (hw : Runs e ws) (hg : Runs e gs) :
    Runs e (fun x => assemble (ctx x) (s x) (ws x) (gs x)) := by
  have hi := hw.select (fun _ => into) (into_time Runs.slot)
  have ho := hw.select (fun _ => out) (out_time Runs.slot)
  have plainRows := hw.select (fun _ => plain) (plain_time Runs.slot)
  have gateRows := hg.select
    (fun x => render (ctx x) (s x).1 ((ws x).map into) ((ws x).map out))
    (render_time hc.capture hs.fst.capture hi.capture ho.capture Runs.slot)
  exact hc.fst.snd.pair (hs.fst.pair (hs.fst.pair
    (hs.snd.fst.pair (hs.snd.snd.pair (plainRows.append gateRows)))))

theorem finish_time : ComputableInPolyTime (finish (J := J)) code code := by
  have p := Runs.input (fun x : Data J => x)
  exact ((assemble_time p.fst p.snd.fst p.snd.snd.fst p.snd.snd.snd).call execute_time).realize

end ATSP.Runtime.EulerRecord
