/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AdjustSolver
public import ATSP.Runtime.GateTimeRecords

/-! # Identifying the first low exits and computing their replacement flows -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Adjust
open ATSP.Machine Reach BoxLP Compact Rank Finset
open Pricing (vertex val val_vector val_time ind ind_time unitAt unit_time HasVertices)
open Flat (Key row col rowOrder colOrder)

open ATSP.Local GateTape Deletion

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ t, Finset (Fin (n t))} {x : ∀ t, Amount (Fin (n t))}
    {y : ∀ t, Prices.Shore (B t) → ℚ} {w : ∀ t, Fin (l t) → Node (x t) (y t)}
    {G : ∀ t, Control (w t) (D t)} {I J : ∀ t, Fin (l t)}

def solution {m : ℕ} (a b : Amount (Fin m)) (T : Finset (Fin m)) :=
  reply a b T ((Optimize.run (solver standard) (request a b T)).getD 0)

theorem solution_time {z : ∀ t, Amount (Fin (n t))} {T : ∀ t, Finset (Fin (n t))}
    (hx : HasGraph e x) (hz : HasGraph e z) (ht : HasVertices e T) :
    HasGraph e (fun t => solution (x t) (z t) (T t)) := by
  have ha := EulerPaths.transpose_time hx
  have hb := EulerPaths.transpose_time (EulerPaths.difference_time hx hz)
  have f := Process.Journal.cut_time false hx hz ht
  have b := Process.Journal.cut_time true hx hz ht
  have hl := solve_time hx hz ht ((Runs.const 1).sub f)
  have hr := solve_time ha hb ht ((Runs.const 1).sub b)
  have hc := EulerPaths.transpose_time (EulerPaths.difference_time ha hr)
  apply ((f.lt (.const (1/2))).branch hl hc).congr
  intro t
  simp only [solution,reply,Compact.request,Process.Journal.side,Bool.false_eq_true,ite_false,ite_true]
  split <;> rfl

local instance {m : ℕ} (a b : Amount (Fin m)) (T : Finset (Fin m)) : Decidable (High a b T) := by
  unfold High
  infer_instance

local instance {m k : ℕ} {S T : Finset (Fin m)} {a : Amount (Fin m)}
    {Y : Prices.Shore S → ℚ} {f : Fin k → Node a Y} (F : Control f T) (i : Fin k) :
    Decidable (Clear F i) := by
  unfold Clear Control.Above
  infer_instance

theorem flag_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    Runs e (fun t => decide (High (x t) ((G t).lower (I t)) (w t (I t)).zone)) := by
  have r := record_time (I := I) hg hi
  exact Process.Journal.high_time (q := fun t => (G t).lower (I t))
    (T := fun t => (w t (I t)).zone) hx (hx.fst.pair r.snd.snd.snd.fst) r.snd.fst

theorem clear_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    Runs e (fun t => decide (Clear (G t) (I t))) := by
  let L := fun t => List.finRange (l t)
  have hj := Runs.item L e (fun _ => Fin.val)
  have hv := above_time (Ω := Cursor L) (G := fun u => G u.w)
    (I := fun u => u.item) (J := fun u => I u.w) (schedule_time hx.fst hg).capture hj hi.capture
  have hh := flag_time (Ω := Cursor L) (G := fun u => G u.w) (I := fun u => u.item)
    hx.capture hg.capture hj
  apply ((EulerPaths.fin_order (count_time hg)).all
    (fun t j => decide ((G t).Above j (I t) → High (x t) ((G t).lower j) (w t j).zone))
    (hv.imp hh)).congr
  intro t
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h i => h i (List.mem_finRange i),fun h i _ => h i⟩

theorem first_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    Runs e (fun t => decide (First (G t) (I t))) :=
  (clear_time (I := I) hx hg hi).conj (flag_time (I := I) hx hg hi).compl

end ATSP.Runtime.Adjust
