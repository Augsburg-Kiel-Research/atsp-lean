/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PivotSegments
public import ATSP.Runtime.SupplyTime

/-! # Constructing the alternatives in both orientations -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.Pivot
open ATSP.Machine Pricing Reach ATSP.Local EulerPaths Decision Rank
open Process.Journal (describe)

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x f : ∀ t, Amount (Fin (n t))} {a : ∀ t, Rates (n t)}
    {A : ∀ t, Finset (Finset (Fin (n t)))} {As : ∀ t, List (Finset (Fin (n t)))}
    {L : ∀ t, List (Fin (n t))} {T : ∀ t, Finset (Fin (n t))}
    {v : ∀ t, ↥(T t)} {vs : ∀ t, List ↥(T t)} {d : ∀ t, ↥(T t) → ↥(T t) → ℚ}
    {P Q : ∀ t, Bundle (Fin (n t))}

theorem flip_time (hd : Distances e (fun t => regionKey (T t)) d) :
    Distances e (fun t => regionKey (T t)) (fun t i j => d t j i) :=
  ⟨fun p i j hz hi hj => hd.run p j i hz hj hi⟩

theorem direction_time (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hs : HasShores e As) (hl : Scan e vs (fun t => regionKey (T t)))
    (ha : HasRates e a) (hh : HasFamily e A)
    (hv : Runs e (fun t => (v t).val.val))
    (hd : Distances e (fun t => regionKey (T t)) d)
    (hp : Scan e (fun t => parts (P t)) (fun _ => segment))
    (hq : Scan e (fun t => parts (Q t)) (fun _ => segment)) :
    Scan e (fun t => direction (L t) (As t) (x t) (vs t) (v t)
      (fun S : A t => (a t).fee S.val) (d t) (P t) (Q t)) (fun _ => describe) := by
  let l := fun t => segments (vs t) (L t) (As t) (x t) (v t) (d t) (P t)
  let r := fun t => segments (vs t) (L t) (As t) (rev (x t)) (v t) (fun i j => d t j i) (Q t)
  have h := segments_time (P := P) (v := v) ho hx ht hs hl hv hd hp
  have g := segments_time (P := Q) (v := v) ho (transpose_time hx) ht hs hl hv (flip_time hd) hq
  let u := fun t => (l t).product (r t)
  let b := fun t => (r t).product (vs t)
  let z := fun t (p : Segment (Fin (n t)) × ↥(T t)) => (segment p.1,p.2.val.val)
  have i := Runs.item u e (fun _ p => (segment p.1,segment p.2))
  have j := Runs.item b e z
  refine Scan.append ((h.product g).mapTo (fun _ p => link p.1 p.2) (fun _ => describe) ?_)
    ((g.product hl).mapTo (fun t p => extra (L t) (As t) (x t) (v t)
      (fun S : A t => (a t).fee S.val) p.1 p.2) (fun _ => describe) ?_)
  · exact link_time (e := read u e (fun _ p => (segment p.1,segment p.2))) (r := fun t => t.item.1) (q := fun t => t.item.2) i.fst i.snd
  · exact extra_time (e := read b e z) (L := fun t => L t.w) (x := fun t => x t.w)
      (T := fun t => T t.w) (As := fun t => As t.w) (a := fun t => a t.w)
      (A := fun t => A t.w) (v := fun t => v t.w)
      (q := fun t => t.item.1) (i := fun t => t.item.2)
      ho.capture hx.capture ht.capture hs.capture ha.capture hh.capture hv.capture j.fst j.snd

theorem pair_time (ho : HasOrder e L) (hx : HasGraph e x) (hf : HasGraph e f)
    (ht : HasVertices e T) (hs : HasShores e As) (hl : Scan e vs (fun t => regionKey (T t)))
    (ha : HasRates e a) (hh : HasFamily e A)
    (hv : Runs e (fun t => (v t).val.val))
    (hd : Distances e (fun t => regionKey (T t)) d) :
    let l := fun t => bundle (L t) (x t) (f t) (T t) (v t).val (As t)
    let r := fun t => bundle (L t) (rev (x t)) (rev (x t - f t)) (T t) (v t).val (As t)
    let Y := fun t (S : A t) => (a t).fee S.val
    Scan e (fun t =>
      direction (L t) (As t) (x t) (vs t) (v t) (Y t) (d t) (l t) (r t) ++
      (direction (L t) (As t) (rev (x t)) (vs t) (v t) (Y t)
        (fun i j => d t j i) (r t) (l t)).map turn) (fun _ => describe) := by
  intro l r Y
  have hp := bundle_time (i := fun t => (v t).val) ho hx hf ht hv hs
  have hq := bundle_time (i := fun t => (v t).val) ho (transpose_time hx)
    (transpose_time (difference_time hx hf)) ht hv hs
  have h := direction_time (P := l) (Q := r) (v := v) ho hx ht hs hl ha hh hv hd hp hq
  have k := direction_time (P := r) (Q := l) (v := v) ho (transpose_time hx) ht hs hl ha hh hv
    (flip_time hd) hq hp
  refine h.append (k.mapTo (fun _ => turn) (fun _ => describe) ?_)
  let us := fun t => direction (L t) (As t) (rev (x t)) (vs t) (v t) (Y t)
    (fun i j => d t j i) (r t) (l t)
  exact turn_time (e := read us e (fun _ => describe)) (w := fun t => t.item) (Runs.item _ _ _)

end ATSP.Runtime.Pivot
