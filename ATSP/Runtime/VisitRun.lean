/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.VisitStep

/-! # The binary implementation of the deletion schedule

Each state is a visited set together with at most n notes. Only after
the last step are the original flow vectors and the paths materialized.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open ATSP.Machine Pricing Reach BoxLP

abbrev Output := List ℕ × List ℕ × List ℕ × List ℚ × PathCode

def output {n : ℕ} (a : Record (Fin n)) : Output :=
  (pack (vertex n) a.prior,pack (vertex n) a.zone,pack (vertex n) a.region,
    Flat.vector a.lower,describe a.path)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {A : ∀ t, Finset (Finset (Fin (n t)))}
    {S : ∀ t, Finset (Fin (n t))} {m : ∀ t, Note (Fin (n t))}
    {pick : ∀ t, Picker (Fin (n t))} {L : ∀ t, List (Fin (n t))}

theorem output_time (hx : HasGraph e x) (hk : PickerTime e pick)
    (hm : HasNote e m) :
    Runs e (fun t => output (Note.record (x t) (pick t) (m t))) := by
  have hs : HasVertices e (fun t => (m t).prior) := hm.fst
  have ht : HasVertices e (fun t => (m t).zone) := hm.snd.fst
  have hw : HasVertices e (fun t => (m t).region) := hm.snd.snd.fst
  have ho : HasVertices e (fun t => (m t).origin) := hm.snd.snd.snd.fst
  have hq := SplitLP.atVisit_time hx hw ho
  have h := hk id (Runs.input e) hs ht hq hm.snd.snd.snd.snd.fst
  exact hs.pair (ht.pair (hw.pair (hq.snd.pair h)))

theorem iterate_time (hx : HasGraph e x) (ha : HasFamily e A) (hl : HasOrder e L)
    (full : ∀ t i, i ∈ L t) (hk : PickerTime e pick) (hs : HasVertices e S) :
    HasState e (fun t => iterate (x t) (A t) (L t) (pick t) (S t,[]) (n t)) := by
  let p := fun t => iterate (x t) (A t) (L t) (pick t) (S t,[])
  let u := fun t i => store (p t i)
  have hn : Runs e n := hx.fst
  have h : Runs (iterInput e n u) (fun v => u v.w (v.i+1)) :=
    step_time (e := iterInput e n u) (x := fun v => x v.w) (A := fun v => A v.w)
      (L := fun v => L v.w) (p := fun v => p v.w v.i) (pick := fun v => pick v.w)
      hx.outer ha.outer hl.outer (fun v => full v.w)
      (hk.base (f := Lap.w) (Runs.input e).outer) Runs.prev
  refine hn.iter u (hs.pair (.const [])) h (capacity_time hn).bound ?_
  intro t i hi
  apply store_size
  have len := length (x t) (A t) (L t) (pick t) (S t,[]) i
  exact len.trans (by simpa using hi)

theorem run_time (hx : HasGraph e x) (ha : HasFamily e A) (hl : HasOrder e L)
    (full : ∀ t i, i ∈ L t) (hk : PickerTime e pick) (hs : HasVertices e S) :
    Scan e (fun t => run (solver standard) (L t) (x t) (A t) (pick t) (S t))
      (fun _ => output) := by
  let l := fun t => (iterate (x t) (A t) (L t) (pick t) (S t,[]) (n t)).2
  have hr : HasNotes e l := (iterate_time (pick := pick) hx ha hl full hk hs).snd
  have h : Runs e (fun t => (l t).map fun m => output (Note.record (x t) (pick t) m)) := by
    refine hr.map (fun t m => output (Note.record (x t) (pick t) m)) ?_
    exact output_time (e := ATSP.Machine.read l e (fun _ => token))
      (x := fun v => x v.w) (pick := fun v => pick v.w) (m := fun v => v.item)
      hx.capture (hk.base (f := Cursor.w) (Runs.input e).capture) (Runs.item _ _ _)
  apply h.congr
  intro t
  simp only [run_eq,Fintype.card_fin,List.map_map,Function.comp_def,l]

end ATSP.Runtime.Process.Journal
