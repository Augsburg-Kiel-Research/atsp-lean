/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.StripsPair
public import ATSP.Machine.RuntimeMenu

/-! # Exact cumulative sums and ordered strip lookup on tapes -/

set_option maxHeartbeats 450000
@[expose] public section
namespace ATSP.Runtime.EulerCircuit
open ATSP.Machine

section
variable {A : Type} (w : A → ℚ) (b t : ℚ) (l : List A)

private theorem sums_eq :
    (List.range (l.map w).length).map
      (fun i => b + ((l.map w).take (i+1)).sum) = Strips.endpoints w b l := by
  induction l generalizing b with
  | nil => simp [Strips.endpoints]
  | cons a l ih =>
    rw [List.map_cons,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Function.comp_def,List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil,
      add_zero,← add_assoc,Strips.endpoints,ih]

private theorem find_eq {B : Type} (f : A → B) :
    let ys := Strips.endpoints w b l
    (((((b :: ys).zip ys).zip (l.map f)).filter fun z =>
      decide (z.1.1 < t ∧ t ≤ z.1.2)).map Prod.snd).head? = (Strips.lookup w b t l).map f := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    dsimp only [Strips.endpoints,Strips.lookup]
    by_cases h : b < t ∧ t ≤ b + w a
    · simp [h]
    · simp only [List.map_cons,List.zip_cons_cons,List.filter_cons,decide_eq_true_eq,h,
        ite_false]
      exact ih _
end

variable {Ω : Type} {R B : Type} [Code R] [Code B] {e : Ω → R}
    {I : Ω → Type} {l : ∀ t, List (I t)} {a : ∀ t, I t → B} {w : ∀ t, I t → ℚ}
    {b u : Ω → ℚ}

theorem endpoints_time (hw : Scan e l w) (hb : Runs e b) :
    Runs e (fun t => Strips.endpoints (w t) (b t) (l t)) := by
  exact ((Runs.count hw).range.select (fun t i => b t + (((l t).map (w t)).take (i+1)).sum)
    (hb.capture.add ((Runs.take hw.capture (Runs.slot.plus (.const 1))).sum))).congr
      fun _ => sums_eq _ _ _

theorem lookup_time (hl : Scan e l a) (hw : Scan e l w) (hb : Runs e b) (hu : Runs e u) :
    Runs e (fun t => (Strips.lookup (w t) (b t) (u t) (l t)).map (a t)) := by
  have ends := endpoints_time hw hb
  have xs := ((hb.cons ends).zip ends).zip hl
  have ys := xs.keep (fun t z => decide (z.1.1 < u t ∧ u t ≤ z.1.2))
    ((Runs.slot.fst.fst.lt hu.capture).conj (hu.capture.le Runs.slot.fst.snd))
  apply ((ys.select (fun _ z => z.2) Runs.slot.snd).atIndex (.const 0)).congr
  intro t
  rw [← List.head?_eq_getElem?]
  exact find_eq _ _ _ _ _

end ATSP.Runtime.EulerCircuit
