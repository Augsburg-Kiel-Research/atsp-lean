/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionGateFlags
public import ATSP.Runtime.OptionRecords
public import ATSP.Runtime.GateTimeRecords

/-! # Reading a return schedule in either orientation -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionGate
open ATSP.Machine
open OptionTape
open Local Gate Deletion Scaled

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}

theorem schedule_time (hn : Runs e n) (h : HasRecords e G) :
    Runs e (fun u => schedule (G u)) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  have hr := record_time (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) h.capture hi
  refine (count_time h).pair (Scan.map (GateTape.verts (n := l) (count_time h)) _ ?_)
  exact (hn.capture.pair hr.snd.snd.snd.fst).pair (hr.snd.snd.fst.pair hr.snd.fst)

theorem reverse_time (hx : HasGraph e x) (h : HasRecords e G) :
    HasRecords e (fun u => reverseControl (G u) (g := Ordered.mirror ∘ w u)
      (fun i => Ordered.mirror_spec (w u i))) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  have hr := record_time (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) h.capture hi
  have hb : HasGraph (read L e (fun _ => Fin.val)) (fun v => (G v.w).lower v.item) :=
    hx.fst.capture.pair hr.snd.snd.snd.fst
  have hd := transpose_time (difference_time hx.capture hb)
  have hw := hr.snd.snd.snd.snd
  have hl := (hw.fst.cons hw.snd.snd).reverse.tail
  have hm := hr.fst.pair (hr.snd.fst.pair (hr.snd.snd.fst.pair
    (hd.snd.pair (hw.snd.fst.pair (hw.fst.pair hl)))))
  apply (Scan.map (GateTape.verts (n := l) (count_time h)) (fun u i =>
    (pack (vertex (n u)) (w u i).prior,pack (vertex (n u)) (w u i).zone,
      pack (vertex (n u)) ((G u).W i),vector (Rank.rev (x u - (G u).lower i)),
      vertex (n u) (w u i).j,vertex (n u) (w u i).i,(vertex (n u) (w u i).i :: (w u i).l.map (vertex (n u))).reverse.tail)) hm).congr
  intro u
  simp only [Process.records,List.ofFn_eq_map,List.map_map,Function.comp_def,
    OptionTape.output,OptionTape.describe,Ordered.mirror,List.map_tail,List.map_reverse,List.map_cons]
  rfl

end ATSP.Runtime.OptionGate
