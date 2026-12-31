/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeFactory
public import ATSP.Runtime.VisitRun
public import ATSP.Runtime.EulerReverse

/-! # Reading the gate schedule from the original or reversed records -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.GateTape
open ATSP.Machine Pricing Reach Local Gate Deletion Scaled Process Process.Journal

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (Fin (n u))} {x : ∀ u, Amount (Fin (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}

abbrev HasRecords (e : Ω → R) {n l : Ω → ℕ} {B D : ∀ u, Finset (Fin (n u))}
    {x : ∀ u, Amount (Fin (n u))} {y : ∀ u, Prices.Shore (B u) → ℚ}
    {w : ∀ u, Fin (l u) → Node (x u) (y u)} (G : ∀ u, Control (w u) (D u)) :=
  Scan e (fun u => Process.records (G u)) (fun _ => Journal.output)

theorem count_time (h : HasRecords e G) : Runs e l :=
  (Scan.count h).congr fun _ => by simp [Process.records]

theorem record_time (h : HasRecords e G) (hi : Runs e (fun u => (I u).val)) :
    Runs e (fun u => (pack (vertex (n u)) (w u (I u)).prior,
      pack (vertex (n u)) (w u (I u)).zone,pack (vertex (n u)) ((G u).W (I u)),
      Flat.vector ((G u).lower (I u)),(w u (I u)).i.val,(w u (I u)).j.val,
      (w u (I u)).l.map Fin.val)) := by
  apply (h.get hi (fun _ => by simp [Process.records])).congr
  intro u
  simp [Process.records,Journal.output,Journal.describe]

theorem schedule_time (hn : Runs e n) (h : HasRecords e G) :
    Runs e (fun u => schedule (G u)) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  have hr := record_time (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) h.capture hi
  refine (count_time h).pair (Scan.map (verts (n := l) (count_time h)) _ ?_)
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
  have hd := EulerPaths.transpose_time (EulerPaths.difference_time hx.capture hb)
  have hw := hr.snd.snd.snd.snd
  have hl := (hw.fst.cons hw.snd.snd).reverse.tail
  have hm := hr.fst.pair (hr.snd.fst.pair (hr.snd.snd.fst.pair
    (hd.snd.pair (hw.snd.fst.pair (hw.fst.pair hl)))))
  apply (Scan.map (verts (n := l) (count_time h)) (fun u i =>
    (pack (vertex (n u)) (w u i).prior,pack (vertex (n u)) (w u i).zone,
      pack (vertex (n u)) ((G u).W i),Flat.vector (Rank.rev (x u - (G u).lower i)),
      (w u i).j.val,(w u i).i.val,((w u i).i.val :: (w u i).l.map Fin.val).reverse.tail)) hm).congr
  intro u
  simp only [Process.records,List.ofFn_eq_map,List.map_map,Function.comp_def,
    Journal.output,Journal.describe,Ordered.mirror,List.map_tail,List.map_reverse,List.map_cons]
  rfl

end ATSP.Runtime.GateTape
