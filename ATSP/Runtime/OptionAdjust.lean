/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionRecords
public import ATSP.Runtime.OptionSolver

/-! # Computing all adjusted records for the return schedule -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
open ATSP.Local Deletion Compact Rank Finset
open Correction (solve_time)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ t, Finset (V (n t))} {x : ∀ t, Amount (V (n t))}
    {y : ∀ t, Prices.Shore (B t) → ℚ} {w : ∀ t, Fin (l t) → Node (x t) (y t)}
    {G : ∀ t, Control (w t) (D t)} {I J : ∀ t, Fin (l t)}

def solution {m : ℕ} (a b : Amount (V m)) (T : Finset (V m)) :=
  reply a b T ((Optimize.run (solver standard) (request a b T)).getD 0)

theorem solution_time {z : ∀ t, Amount (V (n t))} {T : ∀ t, Finset (V (n t))}
    (hx : HasGraph e x) (hz : HasGraph e z) (ht : HasVertices e T) :
    HasGraph e (fun t => solution (x t) (z t) (T t)) := by
  have ha := transpose_time hx
  have hb := transpose_time (difference_time hx hz)
  have f := cut_time false hx hz ht
  have b := cut_time true hx hz ht
  have hl := solve_time hx hz ht ((Runs.const 1).sub f)
  have hr := solve_time ha hb ht ((Runs.const 1).sub b)
  have hc := transpose_time (difference_time ha hr)
  apply ((f.lt (.const (1/2))).branch hl hc).congr
  intro t
  simp only [solution,reply,Compact.request,Process.Journal.side,Bool.false_eq_true,ite_false,ite_true]
  split <;> rfl

local instance {m : ℕ} (a b : Amount (V m)) (T : Finset (V m)) : Decidable (High a b T) := by
  unfold High
  infer_instance

local instance {m k : ℕ} {S T : Finset (V m)} {a : Amount (V m)}
    {Y : Prices.Shore S → ℚ} {f : Fin k → Node a Y} (F : Control f T) (i : Fin k) :
    Decidable (Clear F i) := by
  unfold Clear Control.Above
  infer_instance

theorem flag_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    Runs e (fun t => decide (High (x t) ((G t).lower (I t)) (w t (I t)).zone)) := by
  have r := record_time (I := I) hg hi
  exact high_time (q := fun t => (G t).lower (I t))
    (T := fun t => (w t (I t)).zone) hx (hx.fst.pair r.snd.snd.snd.fst) r.snd.fst

theorem clear_high_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    Runs e (fun t => decide (Clear (G t) (I t))) := by
  let L := fun t => List.finRange (l t)
  have hj := Runs.item L e (fun _ => Fin.val)
  have hv := above_time (Ω := Cursor L) (G := fun u => G u.w)
    (I := fun u => u.item) (J := fun u => I u.w) hg.capture hj hi.capture
  have hh := flag_time (Ω := Cursor L) (G := fun u => G u.w) (I := fun u => u.item)
    hx.capture hg.capture hj
  apply ((EulerPaths.fin_order (count_time hg)).all
    (fun t j => decide ((G t).Above j (I t) → High (x t) ((G t).lower j) (w t j).zone))
    (hv.imp hh)).congr
  intro t
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h i => h i (List.mem_finRange i),fun h i _ => h i⟩

theorem first_low_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    Runs e (fun t => decide (First (G t) (I t))) :=
  (clear_high_time (I := I) hx hg hi).conj (flag_time (I := I) hx hg hi).compl

variable {i j : ∀ t, V (n t)}

theorem group_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hi : Runs e (fun t => (I t).val)) :
    Pricing.HasVertices e (fun t => group (G t) ((G t).W (I t))) := by
  let L := fun t => (univ : Finset (Fin (l t)))
  have h : Pricing.HasVertices e L := Pricing.vertices (count_time hg)
  have f := first_low_time (e := setRead L e (fun t => Pricing.vertex (l t))) (G := fun u => G u.w)
    (I := fun u => u.item) hx.capture hg.capture HasSet.item
  have hh : Pricing.HasVertices e (fun t => queries (G t)) := h.filter (fun t => First (G t)) f
  let q := fun t => queries (G t)
  have a : HasVertices (setRead q e (fun t => Pricing.vertex (l t))) (fun u => (G u.w).W u.item) :=
    (record_time (e := setRead q e (fun t => Pricing.vertex (l t))) (G := fun u => G u.w) (I := fun u => u.item) hg.capture HasSet.item).snd.snd.fst
  have b : HasVertices (setRead q e (fun t => Pricing.vertex (l t))) (fun u => (G u.w).W (I u.w)) :=
    (record_time (I := I) hg hi).snd.snd.fst.capture
  exact hh.filter (fun t k => (G t).W k = (G t).W (I t))
    (a.eq b)

theorem change_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hk : Runs e (fun t => (J t).val))
    (hi : Runs e (fun t => vertex (n t) (i t))) (hj : Runs e (fun t => vertex (n t) (j t))) :
    Runs e (fun t => solution (x t) ((G t).lower (J t)) (w t (J t)).zone (i t,j t) -
      (G t).lower (J t) (i t,j t)) := by
  have r := record_time (I := J) hg hk
  have h : HasGraph e (fun t => (G t).lower (J t)) := hx.fst.pair r.snd.snd.snd.fst
  have z := solution_time (T := fun t => (w t (J t)).zone) hx h r.snd.fst
  exact (flow_time z hi hj).sub (flow_time h hi hj)

theorem joint_time (hx : HasGraph e x) (hg : HasRecords e G)
    (hk : Runs e (fun t => (I t).val))
    (hi : Runs e (fun t => vertex (n t) (i t))) (hj : Runs e (fun t => vertex (n t) (j t))) :
    Runs e (fun t => (Optimize.adjusted (solver standard) (correct standard) (G t)).lower
      (I t) (i t,j t)) := by
  let L := fun t => group (G t) ((G t).W (I t))
  have g : Pricing.HasVertices e L := group_time (I := I) hx hg hk
  have s := g.sum (fun t k => solution (x t) ((G t).lower k) (w t k).zone (i t,j t) -
    (G t).lower k (i t,j t))
    (change_time (e := setRead L e (fun t => Pricing.vertex (l t))) (G := fun u => G u.w)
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
  let L := fun t => (order (n t)).product (order (n t))
  have a := Runs.item L e (fun t => pairCode (n t))
  have h := joint_time (e := read L e (fun t => pairCode (n t))) (G := fun u => G u.w)
    (I := fun u => I u.w) (i := fun u => u.item.1) (j := fun u => u.item.2)
    hx.capture hg.capture hi.capture a.fst a.snd
  refine hx.fst.pair ?_
  apply ((all_pairs_time (order_time hx.fst)).map
    (fun t => (Optimize.adjusted (solver standard) (correct standard) (G t)).lower (I t)) h).congr
  intro t
  exact (vector_list _).symm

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
      pack (vertex (n t)) ((G t).W k),vector
        ((Optimize.adjusted (solver standard) (correct standard) (G t)).lower k),
      vertex (n t) (w t k).i,vertex (n t) (w t k).j,((w t k).l.map (vertex (n t))))) hm).congr
  intro t
  simp only [Process.records,List.ofFn_eq_map,List.map_map,Function.comp_def,
    output,describe]
  rfl

end ATSP.Runtime.OptionTape
