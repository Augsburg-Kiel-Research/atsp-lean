/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerPaths
public import ATSP.Machine.Argmax

/-! # One shortest-walk relaxation on encoded records -/

set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open Network Paths Machine

variable {V A : Type*}

private theorem filtered (l : List V) (p : V → Prop) [DecidablePred p] (f : V → A) :
    l.filterMap (fun x => if p x then some (f x) else none) =
      (l.filter (fun x => decide (p x))).map f := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.filterMap_cons,List.filter_cons]
    by_cases h : p u <;> simp [h,ih]

private def found [DecidableEq V] (v : V) (w : Option (List V)) : Table V :=
  if w = none then [] else [(v,w.getD [])]

private theorem relax [DecidableEq V] (x : Amount V) (D : Finset V) (t : V) (c : V → V → ℚ)
    (L : List V) (T : Table V) :
    L.flatMap (fun s => found s (choose (charge c s) (options x D t T s))) =
      extend x D t c L T := by
  unfold extend
  induction L with
  | nil => rfl
  | cons u L ih =>
    rw [List.flatMap_cons,ih,List.filterMap_cons]
    cases choose (charge c u) (options x D t T u) <;> simp [found]

variable {Ω : Type*} {R B : Type} [Code R] [Code B] [DecidableEq B] {e : Ω → R}
    {X C : Ω → Matrix B} {L D : Ω → List B} {s t : Ω → B} {T : Ω → Table B}

theorem value_time {p : Ω → B × B} (h : Runs e X) (k : Runs e p) :
    Runs e (fun x => value (X x) (p x)) :=
  (h.lookup k).getD (.const 0)

theorem charge_time (hc : Runs e C) (hs : Runs e s) (hl : Runs e L) :
    Runs e (fun x => charge (fee (C x)) (s x) (L x)) := by
  have edges := (hs.cons hl).zip hl
  have terms := edges.select (fun x => value (C x)) (value_time hc.capture .slot)
  exact terms.sum.congr fun _ => charges _ _ _

theorem best_time {xs : Ω → List (List B)} (hc : Runs e C) (hs : Runs e s) (hl : Runs e xs) :
    Runs e (fun x => choose (charge (fee (C x)) (s x)) (xs x)) := by
  apply (hl.records.maxRecord (fun x w => -charge (fee (C x)) (s x) w)
    (charge_time hc.capture hs.capture .slot).neg).congr
  intro x
  rw [minimum]
  simp

theorem options_time (hx : Runs e X) (hd : Runs e D) (hs : Runs e s) (ht : Runs e t)
    (hT : Runs e T) :
    Runs e (fun x => options (value (X x)) (D x).toFinset (t x) (T x) (s x)) := by
  have good := hT.keep (fun x p => decide (0 < value (X x) (s x,p.1)))
    ((Runs.const 0).lt (value_time hx.capture (hs.capture.pair Runs.slot.fst)))
  have steps := good.select (fun _ p => p.1 :: p.2) (Runs.slot.fst.cons Runs.slot.snd)
  have last : Runs e (fun x => if s x = t x then ([[]] : List (List B)) else []) :=
    (hs.equal ht).branch (.const [[]]) (.const [])
  apply ((hd.member hs).branch (last.append steps) (.const [])).congr
  intro x
  simp only [options,List.mem_toFinset,filtered]

theorem extend_time (hx : Runs e X) (hd : Runs e D) (ht : Runs e t) (hc : Runs e C)
    (hl : Runs e L) (hT : Runs e T) :
    Runs e (fun x => extend (value (X x)) (D x).toFinset (t x) (fee (C x)) (L x) (T x)) := by
  refine (hl.selectMany (fun x u => found u (choose (charge (fee (C x)) u)
    (options (value (X x)) (D x).toFinset (t x) (T x) u))) ?_).congr
      (fun x => relax _ _ _ _ _ _)
  let r := read L e (fun _ u => u)
  have u : Runs r (fun i => i.item) := .slot
  have paths := options_time hx.capture hd.capture u ht.capture hT.capture
  have win := best_time hc.capture u paths
  exact (win.equal (.const none)).branch (.const []) (u.pair (win.getD (.const []))).single

theorem row_time (hs : Runs e s) (hT : Runs e T) :
    Runs e (fun x => row (s x) (T x)) := by
  have h := hT.keep (fun x p => decide (p.1 = s x)) (Runs.slot.fst.equal hs.capture)
  apply (h.select (fun _ p => p.2) Runs.slot.snd).congr
  intro x
  rw [row,filtered]

end ATSP.Runtime.EulerPaths
