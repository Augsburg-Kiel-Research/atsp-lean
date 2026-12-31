/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerRun
public import ATSP.Runtime.ReturnTimeBaseline

/-! # Running the short selector in either orientation -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels model point checkGeometry checkPorts normalized Distances)
open Rank ShortPick

def reverse {m : ℕ} (a : Process.Walk (V m)) : Process.Walk (V m) :=
  (a.2.1,a.1,(a.1 :: a.2.2).reverse.tail)

def short {m : ℕ} (L : List (V m)) (full : ∀ i, i ∈ L) (x : Amount (V m))
    (edge : V m → V m → ℚ) (As : List (Finset (V m))) (book : Pricing.Ledger) :
    Process.Picker (V m) :=
  fun S T φ b =>
    if b = true ∧ Return.large L x φ T edge = true then
      (trial L full x φ edge As S T book ∅ false).1
    else if b = true ∧ Return.large L (rev x) (rev (x-φ)) T edge = true then
      reverse (trial L full (rev x) (rev (x-φ)) edge As S T book ∅ false).1
    else Return.baseline L x edge As S T none

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {d : Ω → ℚ} {v : ∀ t, V (n t)} {l L : ∀ t, List (V (n t))}
    {edge : ∀ t, V (n t) → V (n t) → ℚ} {book : Ω → Pricing.Ledger}
    {Q : Ω → Finset ℚ} {H : ∀ t, Local.Candidate (x t) (T t)}
    {W Z : ∀ t, Table.Labels (V (n t) × V (n t)) (T t) Short.row}
    {G : ∀ t, Table.Geometry (T t)}
variable {b : Ω → Bool}

theorem large_time (ho : HasOrder e L) (hx : HasGraph e x) (hφ : HasGraph e φ)
    (ht : HasVertices e T) (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j) :
    Runs e (fun t => Return.large (L t) (x t) (φ t) (T t) (edge t)) := by
  have m := amounts hφ ht
  have d := level_time (s := fun _ => none) ho hx ht hb he (.const 0)
  exact ((Runs.const 0).lt d).conj (((Runs.const (27/100)).lt m.1).conj (m.2.lt (.const (1/2))))

theorem short_call_time (full : ∀ t i, i ∈ L t) (ho : HasOrder e L)
    (hx : HasGraph e x) (ha : HasShores e As)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j)
    (hs : HasVertices e S) (ht : HasVertices e T) (hφ : HasGraph e φ) (hf : Runs e b) :
    Runs e (fun t => describe (short (L t) (full t) (x t) (edge t) (As t) (book t)
      (S t) (T t) (φ t) (b t))) := by
  have hy := transpose_time hx
  have hψ := transpose_time (difference_time hx hφ)
  have f := hf.test.conj (large_time ho hx hφ ht hb he).test
  have g := hf.test.conj (large_time ho hy hψ ht hb he).test
  have q : HasSet e (fun _ => Pricing.number) (fun _ => ∅) := HasSet.empty
  have a := (trial_time full ho hx hφ ha hb he hs ht q false).fst
  have r := (trial_time full ho hy hψ ha hb he hs ht q false).fst
  have z := baseline_time ho hx ha hb he hs ht
  have k := r.snd.fst.pair (r.fst.pair (r.fst.cons r.snd.snd).reverse.tail)
  apply (f.branch a (g.branch k z)).congr
  intro t
  unfold short
  split
  · rfl
  · split
    · simp only [stamp,reverse,describe,List.map_tail,List.map_reverse,List.map_cons]
    · rfl

theorem short_time (full : ∀ t i, i ∈ L t) (ho : HasOrder e L)
    (hx : HasGraph e x) (ha : HasShores e As)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j) :
    PickerTime e (fun t => short (L t) (full t) (x t) (edge t) (As t) (book t)) := by
  intro Γ D inst z f U W q b hz hu hw hq h
  exact short_call_time (L := fun t => L (f t)) (x := fun t => x (f t))
    (As := fun t => As (f t)) (edge := fun t => edge (f t))
    (fun t => full (f t)) (ho.base hz) (hx.base hz) (ha.base hz) (hb.base hz)
    (fun t => he (f t)) hu hw hq h

end ATSP.Runtime.OptionTape
