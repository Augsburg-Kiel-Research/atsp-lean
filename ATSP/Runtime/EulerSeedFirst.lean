/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Machine.RuntimeMenu

/-! # Returning the first successful result of a polynomial family of tests -/

@[expose] public section
namespace ATSP.Machine.Scan

private theorem first_eq {I J B : Type} [DecidableEq B] (l : List I) (f : I → Option J)
    (b : J → B) :
    (((l.map fun i => (f i).map b).filter fun z => !(decide (z = none))).headD none) =
      (l.findSome? f).map b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.findSome?,List.map_cons]
    cases f i
    · exact ih
    · rfl

theorem findSome {Ω : Type*} {R A B : Type} [Code R] [Code A] [Code B] [DecidableEq B]
    {I J : Ω → Type} {e : Ω → R} {l : ∀ t, List (I t)} {a : ∀ t, I t → A}
    (h : Scan e l a) (f : ∀ t, I t → Option (J t)) (b : ∀ t, J t → B)
    (k : Runs (read l e a) (fun u => (f u.w u.item).map (b u.w))) :
    Runs e (fun t => ((l t).findSome? (f t)).map (b t)) := by
  have mapped := h.map (fun t i => (f t i).map (b t)) k
  have kept := Runs.keep mapped (fun _ z => !(decide (z = none)))
    (Runs.slot.equal (.const none)).negBool
  exact (kept.headD (.const none)).congr (fun _ => first_eq _ _ _)

end ATSP.Machine.Scan
