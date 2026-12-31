/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerLP
public import ATSP.Runtime.OptionPickerSegments

/-! # Linking the two arm lists of one successful pivot -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Local Pivot Rank
open Decision (Distances)
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x f : ∀ t, Amount (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {L : ∀ t, List (V (n t))} {T : ∀ t, Finset (V (n t))}
    {S : ∀ t, Finset (V (n t))} {v : ∀ t, ↥(T t)} {vs : ∀ t, List ↥(T t)} {d : ∀ t, ↥(T t) → ↥(T t) → ℚ}
    {P Q : ∀ t, Bundle (V (n t))}


variable {r q : ∀ t, Segment (V (n t))}

theorem link_time (hr : Runs e (fun t => segment (r t))) (hq : Runs e (fun t => segment (q t))) :
    Runs e (fun t => describe (link (r t) (q t))) := by
  apply (hr.fst.pair (hq.fst.pair (hr.snd.append (hq.fst.cons hq.snd).reverse.tail))).congr
  intro t
  simp only [describe,segment,link,List.map_append,List.map_tail,List.map_reverse,List.map_cons]

theorem flip_time (hd : Distances e (fun t => regionKey (T t)) d) :
    Distances e (fun t => regionKey (T t)) (fun t i j => d t j i) :=
  ⟨fun p i j hz hi hj => hd.run p j i hz hj hi⟩


def join {m : ℕ} {D : Finset (V m)} (L : List (V m)) (As : List (Finset (V m)))
    (x : Amount (V m)) (vs : List ↥D) (v : D) (d : D → D → ℚ) (P Q : Bundle (V m)) :=
  let l := Pivot.segments vs L As x v d P
  let r := Pivot.segments vs L As (rev x) v (fun i j => d j i) Q
  (l.product r).map fun z => Pivot.link z.1 z.2

def both {m : ℕ} {D : Finset (V m)} (L : List (V m)) (As : List (Finset (V m)))
    (x : Amount (V m)) (vs : List ↥D) (d : D → D → ℚ) (v : D) :=
  match Pivot.lists (BoxLP.solver BoxLP.standard) L x D v As with
  | none => []
  | some (P,Q) => join L As x vs v d P Q

theorem pair_time (ho : HasOrder e L) (hx : HasGraph e x) (hf : HasGraph e f)
    (ht : HasVertices e T) (hs : HasShores e As) (hl : Scan e vs (fun t => regionKey (T t)))
    (hv : Runs e (fun t => vertex (n t) (v t).val))
    (hd : Distances e (fun t => regionKey (T t)) d) :
    let l := fun t => bundle (L t) (x t) (f t) (T t) (v t).val (As t)
    let r := fun t => bundle (L t) (rev (x t)) (rev (x t - f t)) (T t) (v t).val (As t)
    Scan e (fun t => join (L t) (As t) (x t) (vs t) (v t) (d t) (l t) (r t)) (fun _ => describe) := by
  intro l r
  have hp := bundle_time (i := fun t => (v t).val) ho hx hf ht hv hs
  have hq := bundle_time (i := fun t => (v t).val) ho (transpose_time hx)
    (transpose_time (difference_time hx hf)) ht hv hs
  have h := segments_time (P := l) (v := v) ho hx ht hs hl hv hd hp
  have g := segments_time (P := r) (v := v) ho (transpose_time hx) ht hs hl hv (flip_time hd) hq
  let u := fun t =>
    (segments (vs t) (L t) (As t) (x t) (v t) (d t) (l t)).product
      (segments (vs t) (L t) (As t) (rev (x t)) (v t) (fun i j => d t j i) (r t))
  have i := Runs.item u e (fun _ p => (segment p.1,segment p.2))
  refine (h.product g).mapTo (fun _ p => link p.1 p.2) (fun _ => describe) ?_
  exact link_time (e := read u e (fun _ p => (segment p.1,segment p.2)))
    (r := fun t => t.item.1) (q := fun t => t.item.2) i.fst i.snd

end ATSP.Runtime.OptionTape.ShortPick
