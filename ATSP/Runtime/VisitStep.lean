/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.VisitLookup

/-! # Charging one adaptive deletion step

The walk selector is called on the reconstructed flow and the recorded
answer to every prior high test. Its input has no history argument.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1200000
@[expose] public section
namespace ATSP.Runtime.Process.Journal
open ATSP.Machine Pricing Reach BoxLP Finset

abbrev PathCode := ℕ × ℕ × List ℕ

def describe {n : ℕ} (a : Walk (Fin n)) : PathCode :=
  (a.1.val,a.2.1.val,a.2.2.map Fin.val)

variable {Ω Γ : Type} {R D : Type} [Code R] [Code D] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (Fin (n t))} {A : ∀ t, Finset (Finset (Fin (n t)))}
    {S T W : ∀ t, Finset (Fin (n t))} {p : ∀ t, State (Fin (n t))}
    {pick : ∀ t, Picker (Fin (n t))} {L : ∀ t, List (Fin (n t))}

def PickerTime (e : Ω → R) {n : Ω → ℕ} (pick : ∀ t, Picker (Fin (n t))) : Prop :=
  ∀ {Γ D : Type} [Code D] {z : Γ → D} (f : Γ → Ω)
    {U V : ∀ t, Finset (Fin (n (f t)))} {q : ∀ t, Amount (Fin (n (f t)))} {b : Γ → Bool},
    Runs z (fun t => e (f t)) → HasVertices z U → HasVertices z V → HasGraph z q →
      Runs z b → Runs z (fun t => describe (pick (f t) (U t) (V t) (q t) (b t)))

theorem PickerTime.base (h : PickerTime e pick) {z : Γ → D} {f : Γ → Ω}
    (hz : Runs z (fun t => e (f t))) :
    PickerTime z (fun t => pick (f t)) := by
  intro Δ C inst r g U V q b hr hu hv hq hb
  exact h (f ∘ g) (U := U) (V := V) (q := q) (b := b) (hz.base (p := g) hr) hu hv hq hb

theorem visited_time {w : ∀ t, Walk (Fin (n t))}
    (hs : HasVertices e S) (hw : Runs e (fun t => describe (w t))) :
    HasVertices e (fun t => S t ∪ ((w t).1 :: (w t).2.2).toFinset) := by
  have h : HasOrder e (fun t => (w t).1 :: (w t).2.2) := hw.fst.cons hw.snd.snd
  exact hs.union (h.toSet (a := fun t => vertex (n t)))

theorem update_time (hx : HasGraph e x) (ha : HasFamily e A) (hk : PickerTime e pick)
    (hp : HasState e p) (ht : HasVertices e T) (hw : HasVertices e W) :
    HasState e (fun t => update (x t) (A t) (pick t) (p t) (T t) (W t)) := by
  have hs : HasVertices e (fun t => (p t).1) := hp.fst
  have hq := flow_time hx ha hp hw
  have hb := flags_time hp hw ht
  have h := hk id (Runs.input e) hs ht hq hb
  have hv := visited_time hs h
  have m := note_time hx ha hp ht hw
  apply (hv.pair (hp.snd.append m.single)).congr
  intro t
  simp only [store,update,List.map_append,List.map_cons,List.map_nil]
  rfl


theorem located {V : Type} [DecidableEq V] [Fintype V] {l : List V} (full : ∀ i, i ∈ l)
    (a : Amount V) (B : Finset (Finset V)) {U : Finset V} (h : U ≠ univ) :
    ∃ T W, locate l a B U = some (T,W) := by
  unfold locate
  cases hu : l.find? (fun v => decide (v ∉ U)) with
  | none =>
    apply False.elim
    apply h
    apply eq_univ_of_forall
    intro v
    simpa using List.find?_eq_none.mp hu v (full v)
  | some i => exact ⟨_,_,rfl⟩

theorem step_time (hx : HasGraph e x) (ha : HasFamily e A) (hl : HasOrder e L)
    (full : ∀ t i, i ∈ L t) (hk : PickerTime e pick) (hp : HasState e p) :
    HasState e (fun t => step (x t) (A t) (L t) (pick t) (p t)) := by
  have hs : HasVertices e (fun t => (p t).1) := hp.fst
  apply Runs.split (hs.eq (vertices hx.fst))
  · apply (hp.reindex Subtype.val).congr
    intro t
    change _ = store (step (x t.val) (A t.val) (L t.val) (pick t.val) (p t.val))
    rw [step,ite_eq_left t.property]
  let I := {t // (p t).1 ≠ univ}
  let f : I → Ω := Subtype.val
  choose T W h using fun t : I => located (full (f t)) (x (f t)) (A (f t)) t.property
  have ⟨ht,hw⟩ := locate_time (a := fun t => x (f t)) (A := fun t => A (f t))
    (S := fun t => (p (f t)).1) (L := fun t => L (f t))
    (hx.reindex f) (ha.reindex f) (hs.reindex f) (hl.reindex f) h
  have k := update_time (pick := fun t => pick (f t)) (x := fun t => x (f t)) (A := fun t => A (f t))
    (p := fun t => p (f t)) (hx.reindex f) (ha.reindex f)
    (hk.base (f := f) (Runs.input (fun t => e (f t)))) (hp.reindex f) ht hw
  apply k.congr
  intro t
  change _ = store (step (x (f t)) (A (f t)) (L (f t)) (pick (f t)) (p (f t)))
  rw [step,ite_eq_right t.property,h t]

end ATSP.Runtime.Process.Journal
