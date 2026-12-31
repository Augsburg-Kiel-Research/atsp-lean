/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AdjustRows

/-! # Computing the coefficients and right hand sides of subtree requests -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Adjust
open ATSP.Machine Reach BoxLP Compact Rank Finset
open Pricing (vertex val val_vector val_time ind ind_time unitAt unit_time HasVertices)
open Flat (Key row col rowOrder colOrder)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x y : ∀ t, Amount (Fin (n t))} {T : ∀ t, Finset (Fin (n t))} {w : Ω → ℚ}
    {a b : Ω → Key} {U : Ω → List ℕ} {u v : Ω → ℕ} {l m d : Ω → List ℚ}

theorem flux_time (tag : ℕ) (hu : Runs e u) (hv : Runs e v) (hb : Runs e b) :
    Runs e (fun t => flux tag (u t) (v t) (b t)) :=
  (hb.fst.equal (.const tag)).branch ((hb.snd.fst.equal hu).branch
    ((ind_time hv hb.snd.snd.fst).sub (ind_time hv hb.snd.snd.snd)) (.const 0)) (.const 0)

theorem coefficient_time (hu : Runs e U) (ha : Runs e a) (hb : Runs e b) :
    Runs e (fun t => coefficient (U t) (a t) (b t)) := by
  have i := ha.snd.snd.fst
  have j := ha.snd.snd.snd
  have k := ha.snd.fst
  have p := unit_time hb 0 (.const 0) i j
  have q := unit_time hb 1 (.const 0) i j
  have h := (hu.member i).conj (hu.member j)
  exact (ha.fst.equal (.const 0)).branch (flux_time 0 (.const 0) j hb)
    ((ha.fst.equal (.const 1)).branch (h.branch (.const 0) p)
      ((ha.fst.equal (.const 2)).branch (q.add p)
        ((ha.fst.equal (.const 3)).branch
          (((unit_time hb 2 k i j).add (unit_time hb 3 k i j)).sub q)
          (((hu.member j).branch (flux_time 2 i j hb).neg (.const 0)).sub
            (unit_time hb 4 (.const 0) i j)))))

theorem limit_time (hn : Runs e n) (hu : Runs e U) (hl : Runs e l) (hm : Runs e m)
    (hd : Runs e d) (hw : Runs e w) (ha : Runs e a) :
    Runs e (fun t => limit (n t) (U t) (l t) (m t) (d t) (w t) (a t)) := by
  have i := ha.snd.snd.fst
  have j := ha.snd.snd.snd
  have h := (hu.member i).conj (hu.member j)
  exact (ha.fst.equal (.const 0)).branch ((hd.atIndex j).getD (.const 0))
    ((ha.fst.equal (.const 1)).branch (h.branch (.const 0) (val_time hn hm i j))
      ((ha.fst.equal (.const 2)).branch (val_time hn hl i j)
        ((ha.fst.equal (.const 3)).branch (.const 0)
          ((hu.member j).branch ((j.equal i).branch hw (.const 0)) (.const 0)))))

theorem balance_time (hy : HasGraph e y) :
    Runs e (fun t => (List.finRange (n t)).map (div (y t))) := by
  let L := fun t => List.finRange (n t)
  let r := read L e (fun _ => Fin.val)
  have i := Runs.item L e (fun _ => Fin.val)
  have h (z : ∀ t, Amount (Fin (n t))) (hz : HasGraph e z) :=
    Process.Journal.one_time (e := r) (x := fun t => z t.w) (q := fun t => z t.w)
      (S := fun t => univ) (i := fun t => t.item) false hz.capture hz.capture
      (Pricing.vertices hz.fst).capture i
  exact (EulerPaths.fin_order hy.fst).map (fun t => div (y t))
    ((h y hy).sub (h _ (EulerPaths.transpose_time hy)))

theorem matrix_time (hn : Runs e n) (ht : HasVertices e T) (x y : ∀ t, Amount (Fin (n t)))
    (w : Ω → ℚ) :
    Runs e (fun t => (rowOrder (n t)).items.map fun i =>
      (colOrder (n t)).items.map ((subtree (T t) (x t) (y t) (w t)).matrix i)) := by
  let u := fun t => pack (vertex (n t)) (T t)
  have h := hn.call Flat.cols_time
  have z : Runs e (fun t => (Flat.rows (n t)).map fun i =>
      (Flat.cols (n t)).map (coefficient (u t) i)) := by
    refine (hn.call Flat.rows_time).select (fun t i =>
      (Flat.cols (n t)).map (coefficient (u t) i)) ?_
    refine (h.capture (l := fun t => Flat.rows (n t)) (a := fun _ i => i)).select
      (fun z => coefficient (u z.w) z.item) ?_
    exact coefficient_time ht.capture.capture Runs.slot.capture Runs.slot
  apply z.congr
  intro t
  simp only [u,Flat.rows_eq,Flat.cols_eq,List.map_map,Function.comp_def,coefficient_eq (T t) (x t) (y t) (w t),
    rowOrder,colOrder]

theorem rhs_time (hx : HasGraph e x) (hy : HasGraph e y) (ht : HasVertices e T)
    (hw : Runs e w) :
    Runs e (fun t => (rowOrder (n t)).items.map (subtree (T t) (x t) (y t) (w t)).rhs) := by
  have hn : Runs e n := hx.fst
  let u := fun t => pack (vertex (n t)) (T t)
  let f := fun t => limit (n t) (u t) (Flat.vector (x t)) (Flat.vector (y t))
    ((List.finRange (n t)).map (div (y t))) (w t)
  apply ((hn.call Flat.rows_time).select f (limit_time hn.capture ht.capture hx.snd.capture
    hy.snd.capture (balance_time hy).capture hw.capture Runs.slot)).congr
  intro t
  simp only [f,u,Flat.rows_eq,List.map_map,Function.comp_def,limit_eq,rowOrder]

end ATSP.Runtime.Adjust
