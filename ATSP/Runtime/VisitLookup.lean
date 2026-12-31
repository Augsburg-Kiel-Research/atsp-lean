/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.VisitStore
public import ATSP.Runtime.VisitCost

/-! # Reconstructing the owner split and checking prior deletions -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open ATSP.Machine Pricing Reach BoxLP

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {A : ∀ t, Finset (Finset (Fin (n t)))}
    {T W : ∀ t, Finset (Fin (n t))} {p : ∀ t, State (Fin (n t))}
    {m : ∀ t, Note (Fin (n t))}

theorem first_time (hn : Runs e n) (ha : HasFamily e A) (hp : HasState e p)
    (hw : HasVertices e W) : HasVertices e (fun t => first (A t) (p t) (W t)) := by
  let l := fun t => (p t).2.filter (fun m => decide (W t ∈ opened (A t) m.prior))
  have hl : HasNotes e l := by
    have hs : HasNotes e (fun t => (p t).2) := hp.snd
    refine hs.filter (fun t m => decide (W t ∈ opened (A t) m.prior)) ?_
    have hi := Runs.item (fun t => (p t).2) e (fun _ => token)
    have h := opened_time (e := ATSP.Machine.read (fun t => (p t).2) e (fun _ => token))
      (A := fun u => A u.w) (S := fun u => u.item.prior) hn.capture ha.capture hi.fst
    exact h.mem (i := fun u => W u.w) hw.capture
  have hr := hl.map (fun t a => pack (vertex (n t)) a.prior) (Runs.item l e (fun _ => token)).fst
  apply (hr.headD hp.fst).congr
  intro t
  change ((l t).map fun a => pack (vertex (n t)) a.prior).headD _ =
    pack (vertex (n t)) (((l t).map Note.prior).headD (p t).1)
  cases l t <;> rfl

theorem flow_time (hx : HasGraph e x) (ha : HasFamily e A) (hp : HasState e p)
    (hw : HasVertices e W) : HasGraph e (fun t => flow (x t) (A t) (p t) (W t)) :=
  SplitLP.atVisit_time hx hw (first_time hx.fst ha hp hw)

theorem allow_time (hm : HasNote e m) (hw : HasVertices e W) (ht : HasVertices e T) :
    Runs e (fun t => allow (m t) (W t) (T t)) := by
  have h₁ : HasVertices e (fun t => (m t).region) := hm.snd.snd.fst
  have h₂ : HasVertices e (fun t => (m t).zone) := hm.snd.fst
  exact ((h₁.eq hw).conj (ht.subset h₂)).branch hm.snd.snd.snd.snd.snd (.const true)

theorem flags_time (hp : HasState e p) (hw : HasVertices e W) (ht : HasVertices e T) :
    Runs e (fun t => flags (p t) (W t) (T t)) := by
  have hs : HasNotes e (fun t => (p t).2) := hp.snd
  refine hs.all (fun t m => allow m (W t) (T t)) ?_
  exact allow_time (e := ATSP.Machine.read (fun t => (p t).2) e (fun _ => token))
    (m := fun u => u.item) (W := fun u => W u.w) (T := fun u => T u.w)
    (Runs.item _ _ _) hw.capture ht.capture

theorem note_time (hx : HasGraph e x) (ha : HasFamily e A) (hp : HasState e p)
    (ht : HasVertices e T) (hw : HasVertices e W) :
    HasNote e (fun t => note (x t) (A t) (p t) (T t) (W t)) := by
  have q := flow_time hx ha hp hw
  exact hp.fst.pair (ht.pair (hw.pair ((first_time hx.fst ha hp hw).pair
    ((flags_time hp hw ht).pair (high_time hx q ht)))))

end ATSP.Runtime.Process.Journal
