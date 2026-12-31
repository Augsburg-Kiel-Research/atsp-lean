/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PivotCharges
public import ATSP.Runtime.VisitRun

/-! # Additional paths used in both pivot orientations -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Pivot
open ATSP.Machine Pricing Reach ATSP.Local EulerPaths
open Process.Journal (describe)

def segment {n : ℕ} (p : Segment (Fin n)) := (p.1.val,p.2.map Fin.val)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {a : ∀ t, Rates (n t)}
    {A : ∀ t, Finset (Finset (Fin (n t)))} {As : ∀ t, List (Finset (Fin (n t)))}
    {L : ∀ t, List (Fin (n t))} {T : ∀ t, Finset (Fin (n t))}
    {v i : ∀ t, Fin (n t)} {q r : ∀ t, Segment (Fin (n t))}

theorem shortest_time {c : ∀ t, Fin (n t) → Fin (n t) → ℚ}
    (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hi : Runs e (fun t => (i t).val)) (hv : Runs e (fun t => (v t).val))
    (hc : HasGraph e (fun t ij => c t ij.1 ij.2)) :
    HasOrder e (fun t => (Paths.shortest (L t) (x t) (T t) (c t) (i t) (v t)).getD []) := by
  have hn : Runs e (fun t => Fintype.card (Fin (n t))) :=
    hx.fst.congr (fun _ => (Fintype.card_fin _).symm)
  have he := EulerPaths.shortest_time (V := fun t => Fin (n t)) (f := fun t => vertex (n t))
    (xs := L) (x := x) (reg := T) (c := c) (u := i) (v := v) ho (primal_time hx.fst hx.snd)
    ht (primal_time hc.fst hc.snd) hi hv hn (fun t => grid_primal (x t))
    (fun t => packed_mem _ (T t)) (fun t => grid_primal (fun ij => c t ij.1 ij.2))
  apply (he.getD (.const [])).congr
  intro t
  dsimp only
  cases Paths.shortest (L t) (x t) (T t) (c t) (i t) (v t) <;> rfl

theorem raw_time (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (ha : HasRates e a) (hh : HasFamily e A) (hv : Runs e (fun t => (v t).val))
    (hq : Runs e (fun t => segment (q t))) (hi : Runs e (fun t => (i t).val)) :
    HasOrder e (fun t => Additional.raw (L t) (x t) (T t) (v t)
      (imageWeight (fun S : A t => (a t).fee S.val) (see (q t).1 (q t).2)) (i t)) := by
  let l := fun t => (q t).1 :: (q t).2
  have hl : HasOrder e l := hq.fst.cons hq.snd
  have hu : HasVertices e (fun t => (l t).toFinset) := hl.toSet (a := fun t => vertex (n t))
  have hc := cost_time ha hh hv hu
  have hs := shortest_time (c := fun t => (a t).cost (A t) (v t) (l t).toFinset) ho
    (graph_time hx hh hv) ht hi hv hc
  apply hs.congr
  intro t
  simp only [l,Rates.cost_eq,Additional.raw]

theorem link_time (hr : Runs e (fun t => segment (r t))) (hq : Runs e (fun t => segment (q t))) :
    Runs e (fun t => describe (link (r t) (q t))) := by
  apply (hr.fst.pair (hq.fst.pair (hr.snd.append (hq.fst.cons hq.snd).reverse.tail))).congr
  intro t
  simp only [describe,segment,link,List.map_append,List.map_tail,List.map_reverse,List.map_cons]

theorem turn_time {w : ∀ t, Process.Walk (Fin (n t))} (hw : Runs e (fun t => describe (w t))) :
    Runs e (fun t => describe (turn (w t))) := by
  apply (hw.snd.fst.pair (hw.fst.pair (hw.fst.cons hw.snd.snd).reverse.tail)).congr
  intro t
  simp only [describe,turn,List.map_tail,List.map_reverse,List.map_cons]

theorem extra_time {v i : ∀ t, ↥(T t)}
    (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T) (hs : HasShores e As)
    (ha : HasRates e a) (hh : HasFamily e A) (hv : Runs e (fun t => (v t).val.val))
    (hq : Runs e (fun t => segment (q t))) (hi : Runs e (fun t => (i t).val.val)) :
    Runs e (fun t => describe (extra (L t) (As t) (x t) (v t)
      (fun S : A t => (a t).fee S.val) (q t) (i t))) := by
  have h := raw_time (v := fun t => (v t).val) (i := fun t => (i t).val)
    ho hx ht ha hh hv hq hi
  have hr := normalize_time (s := fun t => (i t).val) ho hx ht hi h
    (remotes_time (v := fun t => (v t).val) hs hv)
  exact link_time (r := fun t => ((i t).val,Additional.route (L t) (As t) (x t) (T t)
    (v t).val (imageWeight (fun S : A t => (a t).fee S.val) (see (q t).1 (q t).2))
      (i t).val)) (hi.pair hr) hq

end ATSP.Runtime.Pivot
