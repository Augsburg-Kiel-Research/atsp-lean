/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionSplit
public import ATSP.Runtime.VisitRun

/-! # Replaying the deletion journal on the subdivided support -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine BoxLP
open Finset Rank
open Reach (opened)
open Process (Picker Walk run)
open Process.Journal (Note State Token Memory unitSize capacity capacity_time side high first
  flow allow flags note update step located iterate length run_eq)

def token {n : ℕ} (a : Note (V n)) : Token :=
  (pack (vertex n) a.prior,pack (vertex n) a.zone,pack (vertex n) a.region,
    pack (vertex n) a.origin,a.clear,a.high)

def store {n : ℕ} (p : State (V n)) : Memory :=
  (pack (vertex n) p.1,p.2.map token)

theorem token_size {n : ℕ} (a : Note (V n)) :
    bits (token a) ≤ 4*unitSize (n+1)+4 := by
  have hb (b : Bool) : bits b = 1 := by cases b <;> rfl
  have h₁ := set_bits a.prior
  have h₂ := set_bits a.zone
  have h₃ := set_bits a.region
  have h₄ := set_bits a.origin
  simp only [token,bits_pair,hb,unitSize]
  omega

theorem store_size {n : ℕ} (p : State (V n)) (hl : p.2.length ≤ n+1) :
    bits (store p) ≤ capacity (n+1) := by
  have h : bits (p.2.map token) ≤ (n+1) * (2*(4*unitSize (n+1)+4)+1) :=
    bits_map hl (fun m _ => token_size m)
  rw [store,bits_pair,capacity]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (set_bits p.1)) 1) h

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}

abbrev HasNotes (e : Ω → R) {n : Ω → ℕ} (l : ∀ t, List (Note (V (n t)))) :=
  Scan e l (fun _ => token)

abbrev HasState (e : Ω → R) {n : Ω → ℕ} (p : ∀ t, State (V (n t))) :=
  Runs e (fun t => store (p t))

abbrev HasNote (e : Ω → R) {n : Ω → ℕ} (m : ∀ t, Note (V (n t))) :=
  Runs e (fun t => token (m t))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x q : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {i j : ∀ t, V (n t)}

theorem side_time (b : Bool) (hx : HasGraph e x) (hq : HasGraph e q)
    (hi : Runs e (fun t => vertex (n t) (i t))) (hj : Runs e (fun t => vertex (n t) (j t))) :
    Runs e (fun t => side b (x t) (q t) (i t,j t)) := by
  cases b
  · exact flow_time hq hi hj
  · exact (flow_time hx hj hi).sub (flow_time hq hj hi)

theorem one_time (b : Bool) (hx : HasGraph e x) (hq : HasGraph e q)
    (hs : HasVertices e S) (hi : Runs e (fun t => vertex (n t) (i t))) :
    Runs e (fun t => ∑ j ∈ S t, side b (x t) (q t) (i t,j)) := by
  refine hs.sum (fun t j => side b (x t) (q t) (i t,j)) ?_
  exact side_time (e := setRead S e (fun t => vertex (n t)))
    (x := fun u => x u.w) (q := fun u => q u.w)
    (i := fun u => i u.w) (j := fun u => u.item) b hx.capture hq.capture hi.capture HasSet.item

theorem cut_time (b : Bool) (hx : HasGraph e x) (hq : HasGraph e q)
    (ht : HasVertices e T) : Runs e (fun t => outgoing (side b (x t) (q t)) (T t)) := by
  refine ht.sum (fun t i => ∑ j ∈ univ \ T t, side b (x t) (q t) (i,j)) ?_
  exact one_time (e := setRead T e (fun t => vertex (n t)))
    (x := fun u => x u.w) (q := fun u => q u.w) (S := fun u => univ \ T u.w)
    (i := fun u => u.item) b hx.capture hq.capture ((vertices hx.fst).diff ht).capture HasSet.item

theorem high_time (hx : HasGraph e x) (hq : HasGraph e q) (ht : HasVertices e T) :
    Runs e (fun t => high (x t) (q t) (T t)) :=
  ((Runs.const (1/2)).le (cut_time false hx hq ht)).conj
    ((Runs.const (1/2)).le (cut_time true hx hq ht))

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (V (n t))} {A : ∀ t, Finset (Finset (V (n t)))}
    {T W : ∀ t, Finset (V (n t))} {p : ∀ t, State (V (n t))}
    {m : ∀ t, Note (V (n t))}

theorem first_time (hn : Runs e n) (ha : HasFamily e A) (hp : HasState e p)
    (hw : HasVertices e W) : HasVertices e (fun t => first (A t) (p t) (W t)) := by
  let l := fun t => (p t).2.filter (fun m => decide (W t ∈ opened (A t) m.prior))
  have hl : HasNotes e l := by
    have hs : HasNotes e (fun t => (p t).2) := hp.snd
    refine hs.filter (fun t m => decide (W t ∈ opened (A t) m.prior)) ?_
    have hi := Runs.item (fun t => (p t).2) e (fun _ => token)
    have h := opened_time (e := ATSP.Machine.read (fun t => (p t).2) e (fun _ => token))
      (A := fun u => A u.w) (S := fun u => u.item.prior) hn.capture ha.capture hi.fst
    exact h.mem (i := fun u => W u.w) hw.capture
  have hr := hl.map (fun t a => pack (vertex (n t)) a.prior) (Runs.item l e (fun _ => token)).fst
  apply (hr.headD hp.fst).congr
  intro t
  change ((l t).map fun a => pack (vertex (n t)) a.prior).headD _ =
    pack (vertex (n t)) (((l t).map Note.prior).headD (p t).1)
  cases l t <;> rfl

theorem state_flow_time (hx : HasGraph e x) (ha : HasFamily e A) (hp : HasState e p)
    (hw : HasVertices e W) : HasGraph e (fun t => flow (x t) (A t) (p t) (W t)) :=
  atVisit_time hx hw (first_time hx.fst ha hp hw)

theorem allow_time (hm : HasNote e m) (hw : HasVertices e W) (ht : HasVertices e T) :
    Runs e (fun t => allow (m t) (W t) (T t)) := by
  have h₁ : HasVertices e (fun t => (m t).region) := hm.snd.snd.fst
  have h₂ : HasVertices e (fun t => (m t).zone) := hm.snd.fst
  exact ((h₁.eq hw).conj (ht.subset h₂)).branch hm.snd.snd.snd.snd.snd (.const true)

theorem flags_time (hp : HasState e p) (hw : HasVertices e W) (ht : HasVertices e T) :
    Runs e (fun t => flags (p t) (W t) (T t)) := by
  have hs : HasNotes e (fun t => (p t).2) := hp.snd
  refine hs.all (fun t m => allow m (W t) (T t)) ?_
  exact allow_time (e := ATSP.Machine.read (fun t => (p t).2) e (fun _ => token))
    (m := fun u => u.item) (W := fun u => W u.w) (T := fun u => T u.w)
    (Runs.item _ _ _) hw.capture ht.capture

theorem note_time (hx : HasGraph e x) (ha : HasFamily e A) (hp : HasState e p)
    (ht : HasVertices e T) (hw : HasVertices e W) :
    HasNote e (fun t => note (x t) (A t) (p t) (T t) (W t)) := by
  have q := state_flow_time hx ha hp hw
  exact hp.fst.pair (ht.pair (hw.pair ((first_time hx.fst ha hp hw).pair
    ((flags_time hp hw ht).pair (high_time hx q ht)))))
variable {Ω Γ : Type} {R D : Type} [Code R] [Code D] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (V (n t))} {A : ∀ t, Finset (Finset (V (n t)))}
    {S T W : ∀ t, Finset (V (n t))} {p : ∀ t, State (V (n t))}
    {pick : ∀ t, Picker (V (n t))} {L : ∀ t, List (V (n t))}

theorem PickerTime.base (h : PickerTime e pick) {z : Γ → D} {f : Γ → Ω}
    (hz : Runs z (fun t => e (f t))) :
    PickerTime z (fun t => pick (f t)) := by
  intro Δ C inst r g U V q b hr hu hv hq hb
  exact h (f ∘ g) (U := U) (W := V) (q := q) (b := b) (hz.base (p := g) hr) hu hv hq hb

theorem visited_time {w : ∀ t, Walk (V (n t))}
    (hs : HasVertices e S) (hw : Runs e (fun t => describe (w t))) :
    HasVertices e (fun t => S t ∪ ((w t).1 :: (w t).2.2).toFinset) := by
  have h : HasOrder e (fun t => (w t).1 :: (w t).2.2) := hw.fst.cons hw.snd.snd
  exact hs.union (h.toSet (a := fun t => vertex (n t)))

theorem update_time (hx : HasGraph e x) (ha : HasFamily e A) (hk : PickerTime e pick)
    (hp : HasState e p) (ht : HasVertices e T) (hw : HasVertices e W) :
    HasState e (fun t => update (x t) (A t) (pick t) (p t) (T t) (W t)) := by
  have hs : HasVertices e (fun t => (p t).1) := hp.fst
  have hq := state_flow_time hx ha hp hw
  have hb := flags_time hp hw ht
  have h := hk id (Runs.input e) hs ht hq hb
  have hv := visited_time hs h
  have m := note_time hx ha hp ht hw
  apply (hv.pair (hp.snd.append m.single)).congr
  intro t
  simp only [store,update,List.map_append,List.map_cons,List.map_nil]
  rfl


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
variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x : ∀ t, Amount (V (n t))} {A : ∀ t, Finset (Finset (V (n t)))}
    {S : ∀ t, Finset (V (n t))} {m : ∀ t, Note (V (n t))}
    {pick : ∀ t, Picker (V (n t))} {L : ∀ t, List (V (n t))}

theorem output_time (hx : HasGraph e x) (hk : PickerTime e pick)
    (hm : HasNote e m) :
    Runs e (fun t => output (Note.record (x t) (pick t) (m t))) := by
  have hs : HasVertices e (fun t => (m t).prior) := hm.fst
  have ht : HasVertices e (fun t => (m t).zone) := hm.snd.fst
  have hw : HasVertices e (fun t => (m t).region) := hm.snd.snd.fst
  have ho : HasVertices e (fun t => (m t).origin) := hm.snd.snd.snd.fst
  have hq := atVisit_time hx hw ho
  have h := hk id (Runs.input e) hs ht hq hm.snd.snd.snd.snd.fst
  exact hs.pair (ht.pair (hw.pair (hq.snd.pair h)))

theorem iterate_time (hx : HasGraph e x) (ha : HasFamily e A) (hl : HasOrder e L)
    (full : ∀ t i, i ∈ L t) (hk : PickerTime e pick) (hs : HasVertices e S) :
    HasState e (fun t => iterate (x t) (A t) (L t) (pick t) (S t,[]) (n t+1)) := by
  let p := fun t => iterate (x t) (A t) (L t) (pick t) (S t,[])
  let u := fun t i => store (p t i)
  have hn : Runs e (fun t => n t+1) := hx.fst.plus (.const 1)
  have h : Runs (iterInput e (fun t => n t+1) u) (fun v => u v.w (v.i+1)) :=
    step_time (e := iterInput e (fun t => n t+1) u) (x := fun v => x v.w) (A := fun v => A v.w)
      (L := fun v => L v.w) (p := fun v => p v.w v.i) (pick := fun v => pick v.w)
      hx.outer ha.outer hl.outer (fun v => full v.w)
      (hk.base (f := Lap.w) (Runs.input e).outer) Runs.prev
  refine hn.iter u (hs.pair (.const [])) h (capacity_time hn).bound ?_
  intro t i hi
  apply store_size
  have len := length (x t) (A t) (L t) (pick t) (S t,[]) i
  exact len.trans (by simpa using hi)

theorem run_time (hx : HasGraph e x) (ha : HasFamily e A) (hl : HasOrder e L)
    (full : ∀ t i, i ∈ L t) (hk : PickerTime e pick) (hs : HasVertices e S) :
    Scan e (fun t => run (solver standard) (L t) (x t) (A t) (pick t) (S t))
      (fun _ => output) := by
  let l := fun t => (iterate (x t) (A t) (L t) (pick t) (S t,[]) (n t+1)).2
  have hr : HasNotes e l := (iterate_time (pick := pick) hx ha hl full hk hs).snd
  have h : Runs e (fun t => (l t).map fun m => output (Note.record (x t) (pick t) m)) := by
    refine hr.map (fun t m => output (Note.record (x t) (pick t) m)) ?_
    exact output_time (e := ATSP.Machine.read l e (fun _ => token))
      (x := fun v => x v.w) (pick := fun v => pick v.w) (m := fun v => v.item)
      hx.capture (hk.base (f := Cursor.w) (Runs.input e).capture) (Runs.item _ _ _)
  apply h.congr
  intro t
  simp only [run_eq,V,Fintype.card_option,Fintype.card_fin,List.map_map,Function.comp_def,l]

end ATSP.Runtime.OptionTape
