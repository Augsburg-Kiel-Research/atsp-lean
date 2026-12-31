/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PeelTime
public import ATSP.Runtime.PivotExtra
public import ATSP.Runtime.Generate
public import ATSP.Runtime.EulerGeometry
public import ATSP.Machine.Argmax

/-! # Computing the two lists of normalized segments at a pivot -/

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

def parts {m : ℕ} (p : Bundle (Fin m)) : List (Segment (Fin m)) :=
  List.ofFn fun j => ((p.row j).start,(p.row j).tail)

def repaired {m : ℕ} (l : List (Fin m)) (g : Amount (Fin m)) (U : Finset (Fin m))
    (i : Fin m) (b : List (Finset (Fin m))) (w : Piece (Fin m) × ℚ) : Segment (Fin m) :=
  let q := Paths.fix l g U i b w.1
  (q.start,q.tail)

theorem bundle_time {i : ∀ t, Fin (n t)}
    (ho : HasOrder e L) (hx : HasGraph e x) (hf : HasGraph e f) (ht : HasVertices e T)
    (hi : Runs e (fun t => (i t).val)) (hs : HasShores e As) :
    Scan e (fun t => parts (bundle (L t) (x t) (f t) (T t) (i t) (As t)))
      (fun _ => segment) := by
  let l := fun t => Decompose.run (L t) (f t) (T t) (i t) 1
  let b := fun t => repaired (L t) (x t) (T t) (i t) (As t)
  let r := read l e (fun _ => Decompose.entry)
  have he (t : Ω) : parts (bundle (L t) (x t) (f t) (T t) (i t) (As t)) =
      (l t).map (b t) := by
    apply List.ext_getElem (by simp [parts,bundle,l])
    intro j h₁ h₂
    simp [parts,bundle,l,b,repaired,Decompose.row,List.get_eq_getElem]
  simp_rw [he]
  refine (Decompose.run_time ho hf ht hi).mapTo b (fun _ => segment) ?_
  have h := Runs.item l e (fun _ => Decompose.entry)
  have hk := normalize_time (e := r) (s := fun t => t.item.1.start)
    (L := fun t => L t.w) (x := fun t => x t.w) (D := fun t => T t.w)
    (l := fun t => t.item.1.tail) (A := fun t => Paths.remotes (As t.w) (i t.w))
    ho.capture hx.capture ht.capture h.fst.snd.fst h.fst.snd.snd (remotes_time hs hi).capture
  exact h.fst.snd.fst.pair hk

theorem far_time (hl : Scan e vs (fun t => regionKey (T t)))
    (hv : Runs e (fun t => (v t).val.val))
    (hd : Distances e (fun t => regionKey (T t)) d) :
    Runs e (fun t => (((vs t).argmax (fun i => d t i (v t))).getD (v t)).val.val) := by
  let k := fun t i => regionKey (T t) i
  have h := hd.run (z := read vs e k) Cursor.w (fun u => u.item) (fun u => v u.w)
    (Runs.input _).fst (Runs.item vs e k) hv.capture
  apply ((hl.maxRecord (fun t i => d t i (v t)) h).getD hv).congr
  intro t
  cases (vs t).argmax (fun i => d t i (v t)) <;> rfl

theorem segments_time (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hs : HasShores e As) (hl : Scan e vs (fun t => regionKey (T t)))
    (hv : Runs e (fun t => (v t).val.val))
    (hd : Distances e (fun t => regionKey (T t)) d)
    (hp : Scan e (fun t => parts (P t)) (fun _ => segment)) :
    Scan e (fun t => segments (vs t) (L t) (As t) (x t) (v t) (d t) (P t))
      (fun _ => segment) := by
  let i := fun t => (((vs t).argmax (fun j => d t j (v t))).getD (v t)).val
  have hi := far_time (v := v) hl hv hd
  have h := zero_time (s := i) (t := fun t => (v t).val) ho hx ht hi hv
  exact (hi.pair (normalize_time (s := i) ho hx ht hi h hs)).cons hp

end ATSP.Runtime.Pivot
