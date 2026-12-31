/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerAmount

/-! # All iterations of the pivot decomposition on the subdivided graph -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Local Decompose

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {f : ∀ t, Amount (V (n t))} {T : ∀ t, Finset (V (n t))}
    {v : ∀ t, V (n t)} {L : ∀ t, List (V (n t))}
    {z : ∀ t, Frame (V (n t))} {p : ∀ t, Piece (V (n t))}

theorem add_time (hn : Runs e n) (hz : Runs e (fun t => store (z t)))
    (hp : Runs e (fun t => encode (p t))) (hs : ∀ t, ((p t).start :: (p t).tail).Nodup) :
    Runs e (fun t => store (add (z t) (p t))) := by
  have hf : HasGraph e (fun t => (z t).f) := hn.pair hz.fst
  have ha := bottleneck_time hf hz.snd.fst hp hs
  have hu := residual_time hf ha hp hs
  apply (hu.snd.pair ((hz.snd.fst.sub ha).pair (hz.snd.snd.append (hp.pair ha).single))).congr
  intro t
  simp only [store,add,List.map_append,List.map_cons,List.map_nil,entry]

theorem advance_time (hn : Runs e n) (hl : HasOrder e L) (ht : HasVertices e T)
    (hv : Runs e (fun t => vertex (n t) (v t))) (hz : Runs e (fun t => store (z t))) :
    Runs e (fun t => store (advance (L t) (T t) (v t) (z t))) := by
  have hf : HasGraph e (fun t => (z t).f) := hn.pair hz.fst
  let opt := fun t => pick (L t) (z t).f (T t) (v t)
  let yes := fun t => 0 < (z t).m ∧ (opt t).isSome = true
  have h : Runs e (fun t => decide (yes t)) :=
    ((Runs.const 0).lt hz.snd.fst).conj (has_pick hl hf ht hv).test
  apply Runs.split h
  · let r : Subtype yes → Ω := Subtype.val
    let a := fun t : Subtype yes => (opt t.val).get t.property.2
    have he (t : Subtype yes) : opt t.val = some (a t) := (Option.some_get _).symm
    have hp := pick_time (L := fun t => L (r t)) (f := fun t => (z (r t)).f)
      (T := fun t => T (r t)) (v := fun t => v (r t)) (p := a)
      (hl.reindex r) (hf.reindex r) (ht.reindex r) (hv.reindex r) he
    apply (add_time (z := fun t => z (r t)) (p := a) (hn.reindex r) (hz.reindex r) hp
      (fun t => simple (he t))).congr
    intro t
    have hh := he t
    unfold opt at hh
    rw [advance,ite_eq_left t.property.1,hh]
  · apply (hz.reindex Subtype.val).congr
    intro t
    rw [advance]
    split
    · next hu =>
      have hno : opt t.val = none := by
        cases hh : opt t.val with
        | none => rfl
        | some a => exact (t.property ⟨hu,by rw [hh]; rfl⟩).elim
      unfold opt at hno
      rw [hno]
    · rfl

theorem run_time (hl : HasOrder e L) (hf : HasGraph e f)
    (ht : HasVertices e T) (hv : Runs e (fun t => vertex (n t) (v t))) :
    Scan e (fun t => run (L t) (f t) (T t) (v t) 1) (fun _ => entry) := by
  let k := fun t => width (n t+1) (Optimize.width (f t))
  let a := fun t => frames (L t) (T t) (v t) (initial (f t))
  let u := fun t i => store (a t i)
  let b := fun t => fuel (n t+1)
  have hn : Runs e (fun t => n t+1) := hf.fst.plus (.const 1)
  have hw : Runs e (fun t => Optimize.width (f t)) :=
    (hf.snd.call Flat.width_time).congr fun t => by rw [vector_list,Pricing.width_order]
  have hk : Runs e k := hw.plus (hw.times (hn.times hn))
  have hs : Runs (iterInput e b u) (fun t => u t.w (t.i+1)) :=
    advance_time (e := iterInput e b u) (L := fun t => L t.w) (T := fun t => T t.w)
      (v := fun t => v t.w) (z := fun t => a t.w t.i) hf.fst.outer hl.outer ht.outer hv.outer Runs.prev
  have cost (t : Ω) (i : ℕ) (hi : i ≤ b t) : bits (u t i) ≤ space (n t+1) (k t) := by
    obtain ⟨D,h⟩ := start_small (f t)
    simp only [V,Fintype.card_option,Fintype.card_fin] at h
    exact store_size (frames_size (L t) (T t) (v t) h i) hi
  have h := (fuel_time hn).iter u (hf.snd.pair (.const (1,[]))) hs (space_time hn hk).bound cost
  apply h.snd.snd.congr
  intro t
  have he := final_rows (L t) (T t) (v t) (f t)
  simp only [V,Fintype.card_option,Fintype.card_fin] at he
  exact congrArg (List.map entry) he

end ATSP.Runtime.OptionTape.ShortPick
