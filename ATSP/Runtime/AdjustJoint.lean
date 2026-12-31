/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AdjustQuery

/-! # Summing the local changes and reading the adjusted schedule -/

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

variable {i j : ∀ t, Fin (n t)}

theorem group_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    HasVertices e (fun t => group (G t) ((G t).W (I t))) := by
  let L := fun t => (univ : Finset (Fin (l t)))
  have h : HasVertices e L := Pricing.vertices (count_time hg)
  have f := first_time (e := setRead L e (fun t => vertex (l t))) (G := fun u => G u.w)
    (I := fun u => u.item) hx.capture hg.capture HasSet.item
  have hh : HasVertices e (fun t => queries (G t)) := h.filter (fun t => First (G t)) f
  let q := fun t => queries (G t)
  have a : HasVertices (setRead q e (fun t => vertex (l t))) (fun u => (G u.w).W u.item) :=
    (record_time (e := setRead q e (fun t => vertex (l t))) (G := fun u => G u.w) (I := fun u => u.item) hg.capture HasSet.item).snd.snd.fst
  have b : HasVertices (setRead q e (fun t => vertex (l t))) (fun u => (G u.w).W (I u.w)) :=
    (record_time (I := I) hg hi).snd.snd.fst.capture
  exact hh.filter (fun t k => (G t).W k = (G t).W (I t))
    (a.eq b)

theorem change_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hk : Runs e (fun t => (J t).val))
    (hi : Runs e (fun t => (i t).val)) (hj : Runs e (fun t => (j t).val)) :
    Runs e (fun t => solution (x t) ((G t).lower (J t)) (w t (J t)).zone (i t,j t) -
      (G t).lower (J t) (i t,j t)) := by
  have r := record_time (I := J) hg hk
  have h : HasGraph e (fun t => (G t).lower (J t)) := hx.fst.pair r.snd.snd.snd.fst
  have z := solution_time (T := fun t => (w t (J t)).zone) hx h r.snd.fst
  exact (flow_time z hi hj).sub (flow_time h hi hj)

theorem joint_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hk : Runs e (fun t => (I t).val))
    (hi : Runs e (fun t => (i t).val)) (hj : Runs e (fun t => (j t).val)) :
    Runs e (fun t => (Optimize.adjusted (solver standard) (correct standard) (G t)).lower
      (I t) (i t,j t)) := by
  let L := fun t => group (G t) ((G t).W (I t))
  have g : HasVertices e L := group_time (I := I) hx hg hk
  have s := g.sum (fun t k => solution (x t) ((G t).lower k) (w t k).zone (i t,j t) -
    (G t).lower k (i t,j t))
    (change_time (e := setRead L e (fun t => vertex (l t))) (G := fun u => G u.w)
      (J := fun u => u.item) (i := fun u => i u.w) (j := fun u => j u.w)
      hx.capture hg.capture HasSet.item hi.capture hj.capture)
  have h : HasGraph e (fun t => (G t).lower (I t)) :=
    hx.fst.pair (record_time (I := I) hg hk).snd.snd.snd.fst
  apply ((flow_time h hi hj).add s).congr
  intro t
  change _ = (G t).lower (I t) (i t,j t) + ∑ k ∈ L t,
    (changeTo (G t) (Optimize.responses (solver standard) (G t)) k (i t,j t) -
      (G t).lower k (i t,j t))
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro k hm
  have hk : k ∈ queries (G t) := (mem_filter.mp hm).1
  rw [changeTo,Optimize.responses,ite_eq_left hk]
  rfl

theorem lower_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    HasGraph e (fun t => (Optimize.adjusted (solver standard) (correct standard) (G t)).lower
      (I t)) := by
  let L := fun t => (List.finRange (n t)).product (List.finRange (n t))
  have a := Runs.item L e (fun _ => EulerPaths.arc)
  have h := joint_time (e := read L e (fun _ => EulerPaths.arc)) (G := fun u => G u.w)
    (I := fun u => I u.w) (i := fun u => u.item.1) (j := fun u => u.item.2)
    hx.capture hg.capture hi.capture a.fst a.snd
  exact hx.fst.pair ((EulerPaths.all_pairs_time (EulerPaths.fin_order hx.fst)).map
    (fun t => (Optimize.adjusted (solver standard) (correct standard) (G t)).lower (I t)) h)

theorem adjusted_time (hx : HasGraph e x) (hg : HasRecords e G) :
    HasRecords e (fun t => Optimize.adjusted (solver standard) (correct standard) (G t)) := by
  let L := fun t => List.finRange (l t)
  have hi := Runs.item L e (fun _ => Fin.val)
  have hr := record_time (Ω := Cursor L) (G := fun u => G u.w)
    (I := fun u => u.item) hg.capture hi
  have hd := lower_time (Ω := Cursor L) (G := fun u => G u.w)
    (I := fun u => u.item) hx.capture hg.capture hi
  have hm := hr.fst.pair (hr.snd.fst.pair (hr.snd.snd.fst.pair
    (hd.snd.pair hr.snd.snd.snd.snd)))
  apply (Scan.map (EulerPaths.fin_order (n := l) (count_time hg)) (fun t k =>
    (pack (vertex (n t)) (w t k).prior,pack (vertex (n t)) (w t k).zone,
      pack (vertex (n t)) ((G t).W k),Flat.vector
        ((Optimize.adjusted (solver standard) (correct standard) (G t)).lower k),
      (w t k).i.val,(w t k).j.val,((w t k).l.map Fin.val))) hm).congr
  intro t
  simp only [Process.records,List.ofFn_eq_map,List.map_map,Function.comp_def,
    Process.Journal.output,Process.Journal.describe]
  rfl

end ATSP.Runtime.Adjust
