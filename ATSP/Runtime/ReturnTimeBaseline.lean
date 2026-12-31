/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeNormalize
public import ATSP.Runtime.ReturnTimeSchedule
public import ATSP.Runtime.OptionReach

/-! # The uniform ordinary walk selector for the path schedules -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {L : ∀u, List (V (n u))} {s t : ∀u,V (n u)} {x : ∀u,Amount (V (n u))}
    {S D : ∀u,Finset (V (n u))} {book : Ω → Pricing.Ledger}
    {edge : ∀u,V (n u) → V (n u) → ℚ} {A : ∀u,List (Finset (V (n u)))}

theorem simple_time (ho : HasOrder e L) (hx : HasGraph e x) (ha : HasShores e A)
    (hu : HasVertices e S) (hd : HasVertices e D)
    (hs : Runs e (fun u => vertex (n u) (s u))) (ht : Runs e (fun u => vertex (n u) (t u))) :
    HasOrder e (fun u => Return.simple (L u) (x u) (A u) (S u) (D u) (s u) (t u)) := by
  refine normalize_time ho hx hd hs (zero_time ho hx hd hs ht)
    (ha.filter (fun u T => decide (Disjoint T (S u))) ?_)
  exact disjoint_time (e := read A e (fun u => pack (vertex (n u))))
    (D := fun q => q.item) (S := fun q => S q.w) (Runs.item _ _ _) hu.capture

theorem baseline_time (ho : HasOrder e L) (hx : HasGraph e x) (ha : HasShores e A)
    (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j)
    (hu : HasVertices e S) (hd : HasVertices e D) :
    Runs e (fun u => describe (Return.baseline (L u) (x u) (edge u) (A u) (S u) (D u) none)) := by
  let a := fun u => Paths.farthest (L u) (x u) (D u) (edge u)
  let q := fun u => (a u).getD (none,none)
  have h := farthest_time ho hx hd hb he
  have k := chosen_pair ho hx hd hb he (s := fun _ => none) (.const 0)
  have d := simple_time (s := fun u => (q u).1) (t := fun u => (q u).2) ho hx ha hu hd k.fst k.snd
  apply ((h.equal (.const none)).branch (.const (0,0,[])) (k.fst.pair (k.snd.pair d))).congr
  intro u
  unfold q a Return.baseline
  cases eq : Paths.farthest (L u) (x u) (D u) (edge u) with
  | none => rfl
  | some ij => simp [describe,arc,eq]

theorem ordinary_time (ho : HasOrder e L) (hx : HasGraph e x) (ha : HasShores e A)
    (hb : Runs e book)
    (he : ∀ u i j, Pricing.tollAt (book u) (vertex (n u) i) (vertex (n u) j) = edge u i j) :
    PickerTime e (fun u => Return.Schedule.ordinary (L u) (x u) (edge u) (A u) none) := by
  intro Γ D _ z f U W q b hz hu hw _ _
  exact baseline_time (L := fun y => L (f y)) (x := fun y => x (f y))
    (edge := fun y => edge (f y)) (A := fun y => A (f y))
    (ho.base (p := f) hz) (hx.base (p := f) hz) (ha.base (p := f) hz)
    (hb.base (p := f) hz) (fun y => he (f y)) hu hw

end ATSP.Runtime.OptionTape
