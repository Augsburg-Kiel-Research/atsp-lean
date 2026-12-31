/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerPairs

/-! # Uniform generation of all paired short walks, including failed pivots -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Local Pivot Rank
open Decision (Distances)
open BoxLP
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x f : ∀ t, Amount (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {L : ∀ t, List (V (n t))} {T : ∀ t, Finset (V (n t))}
    {S : ∀ t, Finset (V (n t))} {v : ∀ t, ↥(T t)} {vs : ∀ t, List ↥(T t)} {d : ∀ t, ↥(T t) → ↥(T t) → ℚ}
    {P Q : ∀ t, Bundle (V (n t))}


theorem both_time (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hs : HasShores e As) (hl : Scan e vs (fun t => regionKey (T t)))
    (hv : Runs e (fun t => vertex (n t) (v t).val))
    (hd : Distances e (fun t => regionKey (T t)) d) :
    Scan e (fun t => both (L t) (As t) (x t) (vs t)
      (d t) (v t)) (fun _ => describe) := by
  let opt := fun t => run (solver standard) (x t) (T t) (v t).val
  let yes := fun t => (opt t).isSome = true
  have h := pivot_time (v := fun t => (v t).val) hx ht hv
  have test : Runs e (fun t => decide (yes t)) := by
    apply h.fst.congr
    intro t
    unfold yes opt
    cases run (solver standard) (x t) (T t) (v t).val <;> rfl
  apply Runs.split test
  · let p : Subtype yes → Ω := Subtype.val
    let g := fun t : Subtype yes => (opt t.val).get t.property
    have hg (t : Subtype yes) : opt t.val = some (g t) := (Option.some_get _).symm
    have hf : HasGraph (fun t => e (p t)) g := by
      refine (hx.fst.reindex p).pair ((h.snd.reindex p).congr ?_)
      intro t
      have hh := hg t
      unfold opt at hh
      simp only [p,hh,Tape.response]
      exact (vector_list _).symm
    apply (pair_time (v := fun t => v (p t)) (L := fun t => L (p t))
      (x := fun t => x (p t)) (As := fun t => As (p t)) (T := fun t => T (p t))
      (vs := fun t => vs (p t))
      (d := fun t => d (p t))
      (ho.reindex p) (hx.reindex p) hf (ht.reindex p) (hs.reindex p) (hl.reindex p)
      (hv.reindex p) (hd.base (p := p) (Runs.input _))).congr
    intro t
    have h₀ := hg t
    unfold opt at h₀
    simp only [both,lists,h₀]
    rfl
  · apply (Runs.const []).congr
    intro t
    have h₀ : opt t.val = none := by
      cases he : opt t.val with
      | none => rfl
      | some z => exact (t.property (by unfold yes; rw [he]; rfl)).elim
    unfold opt at h₀
    simp only [both,lists,h₀]
    rfl

def generated {m : ℕ} (L : List (V m)) (As : List (Finset (V m)))
    (x : Amount (V m)) (D : Finset (V m)) (vs : List ↥D) (d : D → D → ℚ) :=
  ((vs.product vs).map (Pivot.initial L As x D)) ++ vs.flatMap (both L As x vs d)

theorem generate_time (ho : HasOrder e L) (hx : HasGraph e x) (ht : HasVertices e T)
    (hs : HasShores e As) (hl : Scan e vs (fun t => regionKey (T t)))
    (hd : Distances e (fun t => regionKey (T t)) d) :
    Scan e (fun t => generated (L t) (As t) (x t) (T t) (vs t)
      (d t)) (fun _ => describe) := by
  let b := fun t i => regionKey (T t) i
  let l := fun t => (vs t).product (vs t)
  let k := fun t (p : ↥(T t) × ↥(T t)) => (b t p.1,b t p.2)
  have h := Runs.item l e k
  have u := zero_time (e := read l e k) (s := fun t => t.item.1.val) (t := fun t => t.item.2.val)
    (L := fun t => L t.w) (x := fun t => x t.w) (D := fun t => T t.w)
    ho.capture hx.capture ht.capture h.fst h.snd
  have j := normalize_time (e := read l e k) (s := fun t => t.item.1.val)
    (L := fun t => L t.w) (x := fun t => x t.w) (D := fun t => T t.w)
    (A := fun t => As t.w) ho.capture hx.capture ht.capture h.fst u hs.capture
  refine Scan.append ((hl.product hl).mapTo (fun t => initial (L t) (As t) (x t) (T t))
    (fun _ => describe) (h.fst.pair (h.snd.pair j))) (hl.bind
    (fun t => both (L t) (As t) (x t) (vs t)
      (d t)) (fun _ => describe) ?_)
  exact both_time (e := read vs e b) (v := fun t => t.item) (L := fun t => L t.w)
    (x := fun t => x t.w) (As := fun t => As t.w) (T := fun t => T t.w)
    (vs := fun t => vs t.w)
    (d := fun t => d t.w) ho.capture hx.capture ht.capture hs.capture hl.capture
    (Runs.item _ _ _) (hd.base (p := Cursor.w) (Runs.input _).fst)

end ATSP.Runtime.OptionTape.ShortPick
