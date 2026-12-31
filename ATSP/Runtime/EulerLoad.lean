/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Needs
public import ATSP.Runtime.ReachTime

/-! # Binary time for the fixed scale table and boundary load tests -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
namespace ATSP.Runtime.EulerPaths
open ATSP.Machine Pricing Reach ATSP.Certificate.Tour

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R}
    {d y : Ω → ℚ} {n : Ω → ℕ} {a : ∀ t, Amount (Fin (n t))}
    {D : ∀ t, Finset (Fin (n t))}

theorem load_time (row : Scales.Row) (hd : Runs e d) (hy : Runs e y) :
    Runs e (fun t => Local.load row (d t) (y t)) :=
  (hd.mul (.const _)).mul (((Runs.const 1).div hy).min (.const _))

theorem scale_row_time {A : Type} [Code A] (l : List Scales.Row) (c : ℚ)
    {r : Ω → ℚ} (hr : Runs e r) {g : Ω → Option Scales.Row → A}
    (hg : ∀ row, Runs e (fun t => g t row)) :
    Runs e (fun t => g t (Scale.rowFor (r t) c l)) := by
  induction l generalizing c with
  | nil => exact hg none
  | cons i l ih =>
    cases l with
    | nil => exact hg (some i)
    | cons j l =>
      apply ((hr.le (.const (c * Scale.ratioQ i))).branch
        (hg (some i)) (ih (c * Scale.ratioQ i))).congr
      intro t
      rw [Scale.rowFor]
      split <;> rfl

theorem expensive_time (hd : Runs e d) (hy : Runs e y) :
    Runs e (fun t => Paths.expensive (d t) (y t)) := by
  let g := fun t (row : Option Scales.Row) => match row with
    | none => false
    | some i => decide (117/200 + 1/100000000 < Local.load i (d t) (y t))
  refine scale_row_time Scales.rows 2 ((Runs.const 1).div hy) (g := g) ?_
  rintro (_|i)
  · exact .const false
  exact (Runs.const _).lt (load_time i hd hy)

def boundary {m : ℕ} (a : Amount (Fin m)) (D : Finset (Fin m)) (rev : Bool) :=
  ∑ i ∈ D, ∑ j ∈ Finset.univ \ D, if rev then a (j,i) else a (i,j)

theorem boundary_time (ha : HasGraph e a) (hd : HasVertices e D) (rev : Bool) :
    Runs e (fun t => boundary (a t) (D t) rev) := by
  let z := setRead D e (fun t => vertex (n t))
  have hi : Runs z (fun t => t.item.val) := HasSet.item
  have hc : HasVertices z (fun t => Finset.univ \ D t.w) :=
    ((vertices ha.fst).diff hd).capture
  refine hd.sum (fun t i => ∑ j ∈ Finset.univ \ D t,
    if rev then a t (j,i) else a t (i,j)) ?_
  refine hc.sum (fun t j => if rev then a t.w (j,t.item) else a t.w (t.item,j)) ?_
  let y := setRead (fun t => Finset.univ \ D t.w) z (fun t => vertex (n t.w))
  have h : HasGraph y (fun t => a t.w.w) := ha.capture.capture
  have hj : Runs y (fun t => t.item.val) := HasSet.item
  exact (Runs.const rev).test.branch
    (flow_time (u := fun t => t.item) (v := fun t => t.w.item) h hj hi.capture)
    (flow_time (u := fun t => t.w.item) (v := fun t => t.item) h hi.capture hj)

theorem incoming_time (ha : HasGraph e a) (hd : HasVertices e D) :
    Runs e (fun t => incoming (a t) (D t)) := by
  simpa only [boundary,ite_true,incoming] using boundary_time ha hd true

theorem outgoing_time (ha : HasGraph e a) (hd : HasVertices e D) :
    Runs e (fun t => outgoing (a t) (D t)) := by
  simpa only [boundary,Bool.false_eq_true,ite_false,outgoing] using boundary_time ha hd false

end ATSP.Runtime.EulerPaths
