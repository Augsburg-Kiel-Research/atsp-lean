/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerPeel
public import ATSP.Runtime.OptionPickerCertify
public import ATSP.Runtime.ReturnTimeNormalize
public import ATSP.Runtime.Generate

/-! # Recovering the two lists of normalized segments -/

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


def segment {n : ℕ} (p : Segment (V n)) := (vertex n p.1,p.2.map (vertex n))

theorem excludes_time {v : ∀ t, V (n t)} (hs : HasVertices e S) (hv : Runs e (fun t => vertex (n t) (v t))) :
    Runs e (fun t => decide (v t ∉ S t)) := (hs.mem (i := v) hv).compl

theorem remotes_time {v : ∀ t, V (n t)} (ha : HasShores e As) (hv : Runs e (fun t => vertex (n t) (v t))) :
    HasShores e (fun t => Paths.remotes (As t) (v t)) := by
  refine ha.filter (fun t S => decide (v t ∉ S)) ?_
  exact excludes_time (e := ATSP.Machine.read As e (fun t => pack (vertex (n t))))
    (S := fun u => u.item) (v := fun u => v u.w) (Runs.item _ _ _) hv.capture

def parts {m : ℕ} (p : Bundle (V m)) : List (Segment (V m)) :=
  List.ofFn fun j => ((p.row j).start,(p.row j).tail)

def repaired {m : ℕ} (l : List (V m)) (g : Amount (V m)) (U : Finset (V m))
    (i : V m) (b : List (Finset (V m))) (w : Piece (V m) × ℚ) : Segment (V m) :=
  let q := Paths.fix l g U i b w.1
  (q.start,q.tail)

theorem bundle_time {i : ∀ t, V (n t)}
    (ho : HasOrder e L) (hx : HasGraph e x) (hf : HasGraph e f) (ht : HasVertices e T)
    (hi : Runs e (fun t => vertex (n t) (i t))) (hs : HasShores e As) :
    Scan e (fun t => parts (bundle (L t) (x t) (f t) (T t) (i t) (As t)))
      (fun _ => segment) := by
  let l := fun t => Decompose.run (L t) (f t) (T t) (i t) 1
  let b := fun t => repaired (L t) (x t) (T t) (i t) (As t)
  let r := read l e (fun _ => entry)
  have he (t : Ω) : parts (bundle (L t) (x t) (f t) (T t) (i t) (As t)) =
      (l t).map (b t) := by
    apply List.ext_getElem (by simp [parts,bundle,l])
    intro j h₁ h₂
    simp [parts,bundle,l,b,repaired,Decompose.row,List.get_eq_getElem]
  simp_rw [he]
  refine (run_time ho hf ht hi).mapTo b (fun _ => segment) ?_
  have h := Runs.item l e (fun _ => entry)
  have hk := normalize_time (e := r) (s := fun t => t.item.1.start)
    (L := fun t => L t.w) (x := fun t => x t.w) (D := fun t => T t.w)
    (l := fun t => t.item.1.tail) (A := fun t => Paths.remotes (As t.w) (i t.w))
    ho.capture hx.capture ht.capture h.fst.snd.fst h.fst.snd.snd (remotes_time hs hi).capture
  exact h.fst.snd.fst.pair hk

theorem far_time (hl : Scan e vs (fun t => regionKey (T t)))
    (hv : Runs e (fun t => vertex (n t) (v t).val))
    (hd : Distances e (fun t => regionKey (T t)) d) :
    Runs e (fun t => vertex (n t) (((vs t).argmax (fun i => d t i (v t))).getD (v t)).val) := by
  let k := fun t i => regionKey (T t) i
  have h := hd.run (z := read vs e k) Cursor.w (fun u => u.item) (fun u => v u.w)
    (Runs.input _).fst (Runs.item vs e k) hv.capture
  apply ((hl.maxRecord (fun t i => d t i (v t)) h).getD hv).congr
  intro t
  cases (vs t).argmax (fun i => d t i (v t)) <;> rfl

theorem segments_time (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hs : HasShores e As) (hl : Scan e vs (fun t => regionKey (T t)))
    (hv : Runs e (fun t => vertex (n t) (v t).val))
    (hd : Distances e (fun t => regionKey (T t)) d)
    (hp : Scan e (fun t => parts (P t)) (fun _ => segment)) :
    Scan e (fun t => segments (vs t) (L t) (As t) (x t) (v t) (d t) (P t))
      (fun _ => segment) := by
  let i := fun t => (((vs t).argmax (fun j => d t j (v t))).getD (v t)).val
  have hi := far_time (v := v) hl hv hd
  have h := zero_time (s := i) (t := fun t => (v t).val) ho hx ht hi hv
  exact (hi.pair (normalize_time (s := i) ho hx ht hi h hs)).cons hp

end ATSP.Runtime.OptionTape.ShortPick
