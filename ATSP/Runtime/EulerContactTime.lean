/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerContact
public import ATSP.Machine.RuntimeMenu

/-! # Uniform binary time for both gate endpoint scans -/

@[expose] public section
namespace ATSP.Runtime.EulerStack
open Machine Turing.MultiTapeTM

abbrev Incidences (J A : Type) := A × List J × List (WireEnd J A) × List (WireEnd J A)

def locateAll {A J : Type} [DecidableEq J] (p : Incidences J A) :=
  contacts p.1 p.2.1 p.2.2.1 p.2.2.2

variable {Ω : Type*} {R A J : Type} [Code R] [Code A] [Code J] [DecidableEq J]
    {e : Ω → R} {r : Ω → A} {g : Ω → J} {ks : Ω → List J}
    {ins outs : Ω → List (WireEnd J A)}

theorem endpoint_time (hr : Runs e r) (hg : Runs e g) (hi : Runs e ins) :
    Runs e (fun x => endpoint (r x) (g x) (ins x)) := by
  have key := hg.call (ComputableInPolyTime.optionSome code)
  have hits := hi.keep (fun x p => decide (p.1 = some (g x) ∧ p.2.1 ≠ 0))
    ((Runs.slot.fst.equal key.capture).conj (Runs.slot.snd.fst.equal (.const 0)).compl)
  exact (hits.select (fun _ p => p.2.2) Runs.slot.snd.snd).headD hr

theorem contacts_time (hr : Runs e r) (hk : Runs e ks)
    (hi : Runs e ins) (ho : Runs e outs) :
    Runs e (fun x => contacts (r x) (ks x) (ins x) (outs x)) := by
  refine hk.select _ ?_
  exact Runs.slot.pair ((endpoint_time hr.capture .slot hi.capture).pair
    (endpoint_time hr.capture .slot ho.capture))

theorem locateAll_time : ComputableInPolyTime (locateAll (A := A) (J := J)) code code := by
  have h := Runs.input (fun p : Incidences J A => p)
  exact (contacts_time h.fst h.snd.fst h.snd.snd.fst h.snd.snd.snd).realize

end ATSP.Runtime.EulerStack
