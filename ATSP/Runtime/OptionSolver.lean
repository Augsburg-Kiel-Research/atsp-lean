/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionRows

/-! # Computing and projecting the correction LP -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
namespace Correction
open Compact Rank Finset
open Pricing (ind unitAt)
open Flat (Key)
open Adjust (flux limit coefficient coefficient_time limit_time)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x y : ∀ t, Amount (V (n t))} {T : ∀ t, Finset (V (n t))} {w : Ω → ℚ}
    {a b : Ω → Key} {U : Ω → List ℕ} {u v : Ω → ℕ} {l m d : Ω → List ℚ}

theorem balance_time (hy : HasGraph e y) :
    Runs e (fun t => (order (n t)).map (div (y t))) := by
  let L := fun t => order (n t)
  let r := read L e (fun t => vertex (n t))
  have i := Runs.item L e (fun t => vertex (n t))
  have h (z : ∀ t, Amount (V (n t))) (hz : HasGraph e z) :=
    one_time (e := r) (x := fun t => z t.w) (q := fun t => z t.w)
      (S := fun t => univ) (i := fun t => t.item) false hz.capture hz.capture
      (vertices hz.fst).capture i
  exact (order_time hy.fst).map (fun t => div (y t))
    ((h y hy).sub (h _ (transpose_time hy)))

theorem matrix_time (hn : Runs e n) (ht : HasVertices e T) (x y : ∀ t, Amount (V (n t)))
    (w : Ω → ℚ) :
    Runs e (fun t => (rowOrder (n t)).items.map fun i =>
      (colOrder (n t)).items.map ((subtree (T t) (x t) (y t) (w t)).matrix i)) := by
  let u := fun t => pack (vertex (n t)) (T t)
  have h := (hn.plus (.const 1)).call Flat.cols_time
  have z : Runs e (fun t => (Flat.rows (n t+1)).map fun i =>
      (Flat.cols (n t+1)).map (coefficient (u t) i)) := by
    refine ((hn.plus (.const 1)).call Flat.rows_time).select (fun t i =>
      (Flat.cols (n t+1)).map (coefficient (u t) i)) ?_
    refine (h.capture (l := fun t => Flat.rows (n t+1)) (a := fun _ i => i)).select
      (fun z => coefficient (u z.w) z.item) ?_
    exact coefficient_time ht.capture.capture Runs.slot.capture Runs.slot
  apply z.congr
  intro t
  simp only [u,rows_eq,cols_eq,List.map_map,Function.comp_def,coefficient_eq (T t) (x t) (y t) (w t),
    rowOrder,colOrder]

theorem rhs_time (hx : HasGraph e x) (hy : HasGraph e y) (ht : HasVertices e T)
    (hw : Runs e w) :
    Runs e (fun t => (rowOrder (n t)).items.map (subtree (T t) (x t) (y t) (w t)).rhs) := by
  have hn : Runs e n := hx.fst
  let u := fun t => pack (vertex (n t)) (T t)
  let f := fun t => limit (n t+1) (u t) (vector (x t)) (vector (y t))
    ((order (n t)).map (div (y t))) (w t)
  apply (((hn.plus (.const 1)).call Flat.rows_time).select f (limit_time (hn.plus (.const 1)).capture ht.capture hx.snd.capture
    hy.snd.capture (balance_time hy).capture hw.capture Runs.slot)).congr
  intro t
  simp only [f,u,rows_eq,List.map_map,Function.comp_def,limit_eq,rowOrder]

variable {m : ℕ}

def input (p : Input (V m)) :=
  Tape.query inferInstance (colOrder m) (Bound.stack p.matrix)
    (Bound.right p.rhs (Col (V m))) (Optimize.width p.rhs)

def entries (p : Input (V m)) :=
  (rowOrder m).items.map fun i => (colOrder m).items.map (p.matrix i)

def rhs (p : Input (V m)) := (rowOrder m).items.map p.rhs

theorem input_eq (p : Input (V m)) :
    input p = (((Flat.cols (m+1)).length,Flat.width (rhs p)),Flat.finish
      ((entries p,rhs p),((Flat.units (m+1) (Flat.cols (m+1)),[]),((Flat.cols (m+1)).length,0,0)))) := by
  have expansion : (inferInstance : Order (Row (V m) ⊕ Row (V m) ⊕ Col (V m))).items =
      (rowOrder m).items.map Sum.inl ++
        ((rowOrder m).items.map Sum.inl ++ (colOrder m).items.map Sum.inr).map Sum.inr := rfl
  simp only [input,Tape.query,expansion,Flat.finish,rhs,entries,Pricing.width_order,
    units_cols]
  simp only [cols_eq,List.length_map,Bound.stack,Bound.right,
    List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    List.replicate_zero,List.append_nil,Pi.zero_apply,List.map_const']
  rfl

theorem answer_eq (p : Input (V m)) : Tape.solve (input p) =
    Tape.response (colOrder m) (Optimize.run (solver standard) p) := by
  rw [input,Tape.solve_eq]
  rfl

theorem take_eq (z : Col (V m) → ℚ) :
    ((colOrder m).items.map z).take ((m+1)*(m+1)) = vector (project z) := by
  have hh : (vector (project z)).length = (m+1)*(m+1) := by
    rw [vector_list,List.length_map,Order.length,Fintype.card_prod, show Fintype.card (V m) = m + 1 by simp [V]]
  let rest := (inferInstance : Order
    (Compact.Arc (V m) ⊕ (V m × Compact.Arc (V m)) ⊕
      (V m × Compact.Arc (V m)) ⊕ (V m × V m))).items
  have h : (colOrder m).items = (inferInstance : Order (V m × V m)).items.map
      Compact.arc ++ rest.map Sum.inr := rfl
  rw [h,List.map_append,List.map_map,← hh,vector_list]
  exact List.take_left

theorem input_time (hx : HasGraph e x) (hy : HasGraph e y) (ht : HasVertices e T)
    (hw : Runs e w) :
    Runs e (fun t => input (subtree (T t) (x t) (y t) (w t))) := by
  have hn : Runs e n := hx.fst
  have hn1 := hn.plus (.const 1)
  have hc := hn1.call Flat.cols_time
  have hz := (hn1.pair hc).call Flat.units_time
  have hb := rhs_time hx hy ht hw
  have h := (matrix_time hn ht x y w).pair hb
  have h₀ : Runs e (fun _ => ([] : List (List ℚ))) := .const []
  have hs := (h.pair ((hz.pair h₀).pair (hc.count.pair (.const (0,(0:ℚ)))))).call Flat.finish_time
  exact ((hc.count.pair (hb.call Flat.width_time)).pair hs).congr fun _ => (input_eq _).symm

theorem solve_time (hx : HasGraph e x) (hy : HasGraph e y) (ht : HasVertices e T)
    (hw : Runs e w) :
    HasGraph e (fun t => project ((Optimize.run (solver standard)
      (subtree (T t) (x t) (y t) (w t))).getD 0)) := by
  have hn : Runs e n := hx.fst
  have h := (input_time hx hy ht hw).call Tape.solve_time
  have z := hx.snd.select (fun _ _ => (0 : ℚ)) (.const 0)
  refine hn.pair ?_
  apply (h.fst.test.branch (h.snd.take ((hn.plus (.const 1)).times (hn.plus (.const 1)))) z).congr
  intro t
  dsimp only
  rw [answer_eq]
  cases Optimize.run (solver standard) (subtree (T t) (x t) (y t) (w t)) with
  | none => simp only [Tape.response,Bool.false_eq_true,ite_false,Option.getD_none,
      vector_list,List.map_map]; rfl
  | some a => exact take_eq a

end Correction

end ATSP.Runtime.OptionTape
