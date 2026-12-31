/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AdjustTime

/-! # Uniform binary solution of a single subtree LP -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Adjust
open ATSP.Machine Reach BoxLP Compact Rank Finset
open Pricing (vertex val val_vector val_time ind ind_time unitAt unit_time HasVertices)
open Flat (Key row col rowOrder colOrder)

variable {m : ℕ}

def input (p : Input (Fin m)) :=
  Tape.query inferInstance (colOrder m) (Bound.stack p.matrix)
    (Bound.right p.rhs (Col (Fin m))) (Optimize.width p.rhs)

def entries (p : Input (Fin m)) :=
  (rowOrder m).items.map fun i => (colOrder m).items.map (p.matrix i)

def rhs (p : Input (Fin m)) := (rowOrder m).items.map p.rhs

theorem input_eq (p : Input (Fin m)) :
    input p = (((Flat.cols m).length,Flat.width (rhs p)),Flat.finish
      ((entries p,rhs p),((Flat.units m (Flat.cols m),[]),((Flat.cols m).length,0,0)))) := by
  have expansion : (inferInstance : Order (Row (Fin m) ⊕ Row (Fin m) ⊕ Col (Fin m))).items =
      (rowOrder m).items.map Sum.inl ++
        ((rowOrder m).items.map Sum.inl ++ (colOrder m).items.map Sum.inr).map Sum.inr := rfl
  simp only [input,Tape.query,expansion,Flat.finish,rhs,entries,Pricing.width_order,
    Flat.units_cols]
  simp only [Flat.cols_eq,List.length_map,Bound.stack,Bound.right,
    List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    List.replicate_zero,List.append_nil,Pi.zero_apply,List.map_const']
  rfl

theorem answer_eq (p : Input (Fin m)) : Tape.solve (input p) =
    Tape.response (colOrder m) (Optimize.run (solver standard) p) := by
  rw [input,Tape.solve_eq]
  rfl

theorem take_eq (z : Col (Fin m) → ℚ) :
    ((colOrder m).items.map z).take (m*m) = Flat.vector (project z) := by
  have hh : (Flat.vector (project z)).length = m*m := by
    rw [Flat.vector,List.length_map,Order.length,Fintype.card_prod,Fintype.card_fin]
  let rest := (inferInstance : Order
    (Compact.Arc (Fin m) ⊕ (Fin m × Compact.Arc (Fin m)) ⊕
      (Fin m × Compact.Arc (Fin m)) ⊕ (Fin m × Fin m))).items
  have h : (colOrder m).items = (inferInstance : Order (Fin m × Fin m)).items.map
      Compact.arc ++ rest.map Sum.inr := rfl
  rw [h,List.map_append,List.map_map,← hh]
  exact List.take_left

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x y : ∀ t, Amount (Fin (n t))} {T : ∀ t, Finset (Fin (n t))} {w : Ω → ℚ}
    {a b : Ω → Key} {U : Ω → List ℕ} {u v : Ω → ℕ} {l m d : Ω → List ℚ}

theorem input_time (hx : HasGraph e x) (hy : HasGraph e y) (ht : HasVertices e T)
    (hw : Runs e w) :
    Runs e (fun t => input (subtree (T t) (x t) (y t) (w t))) := by
  have hn : Runs e n := hx.fst
  have hc := hn.call Flat.cols_time
  have hz := (hn.pair hc).call Flat.units_time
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
  apply (h.fst.test.branch (h.snd.take (hn.times hn)) z).congr
  intro t
  dsimp only
  rw [answer_eq]
  cases Optimize.run (solver standard) (subtree (T t) (x t) (y t) (w t)) with
  | none => simp only [Tape.response,Bool.false_eq_true,ite_false,Option.getD_none,
      Flat.vector,List.map_map]; rfl
  | some a => exact take_eq a

end ATSP.Runtime.Adjust
