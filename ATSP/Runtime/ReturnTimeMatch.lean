/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnTimeRows

/-! # Computing the selected assignment on nested labels -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine Assignment BoxLP Turing.MultiTapeTM

variable {Ω : Type*} {R A : Type} [Code R] [Code A] {e : Ω → R}
    [Inhabited A] [DecidableEq A] {l : Ω → List A} {m : Ω → Matrix A} {v : Ω → ℕ}

theorem row_time (hl : Runs e l) (hd : Runs e m) (hv : Runs e v) :
    Runs e (fun x => row (l x) (m x) (v x)) := by
  have k := hl.count
  have i := (hv.subN k).divN k
  have j := (hv.subN k).modN k
  have s := (hl.atIndex i).getD (.const default)
  have t := (hl.atIndex j).getD (.const default)
  have r := (hd.lookup (s.pair t)).getD (.const 0)
  exact (hv.ltN k).branch ((k.plus hv).pair (hv.pair (.const (1,0,0))))
    (i.pair ((k.plus j).pair ((Runs.const 0).pair ((Runs.const 1).pair r))))

theorem request_time (hl : Runs e l) (hd : Runs e m) :
    Runs e (fun x => request (l x) (m x)) := by
  have k := hl.count
  exact (k.plus k).pair ((k.plus (k.times k)).range.select
    (fun x => row (l x) (m x)) (row_time hl.capture hd.capture .slot))

variable {U : Ω → Type} [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)]
    {o : ∀ x, Order (U x)} {a : ∀ x, U x → A} {i j : ∀ x, U x}
    {d : ∀ x, U x → U x → ℚ}

def flow {U : Type} [Fintype U] [DecidableEq U] (o : Order U) (d : U → U → ℚ) (i j : U) :=
  Flow.solve (Match.circuit d) (index o) (.inr (i,j))

theorem flow_time (ha : ∀ x, Function.Injective (a x))
    (ho : Scan e (fun x => (o x).items) a)
    (hd : Runs e (fun x => costs (o x) (a x) (d x)))
    (hi : Runs e (fun x => a x (i x))) (hj : Runs e (fun x => a x (j x))) :
    Runs e (fun x => flow (o x) (d x) (i x) (j x)) := by
  have s := (Runs.pair ho hi).call (ComputableInPolyTime.idxOf code)
  have t := (Runs.pair ho hj).call (ComputableInPolyTime.idxOf code)
  have k := ho.count
  apply (FlowTape.value_time (request_time ho hd) (k.plus (t.plus (k.times s)))).congr
  intro x
  dsimp only
  have index : (arcIndex (o x) (.inr (i x,j x))).val =
      (o x).items.length + ((o x).rank (j x) + (o x).items.length * (o x).rank (i x)) := rfl
  rw [request_eq _ _ _ (ha x),rank_eq _ _ (ha x),rank_eq _ _ (ha x),
    ← index,FlowTape.value_eq]
  rfl

omit [Inhabited A] [DecidableEq A] [∀ x, Fintype (U x)] [∀ x, DecidableEq (U x)] in
theorem pick_time {w : ∀ x, U x → ℚ} (ho : Scan e (fun x => (o x).items) a)
    (hi : Runs e (fun x => a x (i x)))
    (hw : Runs (read (fun x => (o x).items) e a) (fun u => w u.w u.item)) :
    Runs e (fun x => a x (scan (o x) (w x) (i x))) := by
  have ht := ho.filter (fun x j => decide (w x j = 1)) (hw.equal (.const 1))
  apply ((Runs.atIndex ht (.const 0)).getD hi).congr
  intro x
  rw [← List.head?_eq_getElem?,List.head?_map,List.head?_filter,scan]
  cases (o x).items.find? (fun j => decide (w x j = 1)) <;> rfl

theorem solve_time (ha : ∀ x, Function.Injective (a x))
    (ho : Scan e (fun x => (o x).items) a)
    (hd : Runs e (fun x => costs (o x) (a x) (d x)))
    (hi : Runs e (fun x => a x (i x))) :
    Runs e (fun x => a x (Match.solve (o x).items (o x).full (d x) (i x))) := by
  let l := fun x => (o x).items
  apply Runs.congr (pick_time (i := i) (o := o) (w := fun x j => flow (o x) (d x) (i x) j)
    ho hi (flow_time (Ω := Cursor l) (o := fun u => o u.w) (a := fun u => a u.w)
      (i := fun u => i u.w) (j := fun u => u.item) (d := fun u => d u.w)
      (fun u => ha u.w) (Runs.capture ho) hd.capture hi.capture (Runs.item _ _ _)))
  intro x
  have hh : Order.ofList (o x).items (o x).full = o x := by
    unfold Order.ofList
    simp only [List.dedup_eq_self.mpr (o x).nodup]
  rw [Match.solve]
  dsimp only
  rw [hh]
  rfl

end ATSP.Runtime.ReturnTime
