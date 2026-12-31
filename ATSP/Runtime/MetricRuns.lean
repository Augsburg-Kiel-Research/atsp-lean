/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatInputModes
public import ATSP.Machine.RuntimeMenu

/-! # Binary input and output for algorithms on numbered vertices

The validity hypotheses may depend on the metric. The machine is total
and polynomial on the record type. Neither a proof of validity nor an
enumeration of valid instances is supplied to the machine.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 350000
@[expose] public section
namespace ATSP.Runtime.MetricTape
open ATSP.Machine Turing.MultiTapeTM

abbrev Record := ℕ × List ℚ × ℕ × ℕ
abbrev TourRecord := ℕ × List ℚ × ℕ

def record {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n) : Record :=
  (n,entries c,s.val,t.val)

def tourRecord {n : ℕ} (c : DirectedMetric (Fin n)) (s : Fin n) : TourRecord :=
  (n,entries c,s.val)

theorem record_time :
    ComputableInPolyTime (fun z => record z.2.2 z.2.1.1 z.2.1.2) encInstance code := by
  have a := Flat.flat_time
  exact a.fst'.fst'.prod (a.snd'.prod a.fst'.snd')

theorem tourRecord_time :
    ComputableInPolyTime (fun z => tourRecord z.2.2 z.2.1) encTour code := by
  have a := Flat.flat_tour_time
  exact a.fst'.fst'.prod (a.snd'.prod a.fst'.snd'.fst')

theorem output_time :
    ComputableInPolyTime (fun l : List ℕ => l) code (encList encNat) := by
  have h := ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
  apply h.of_enc_eq
  intro l
  simp

/-- A bound on the actual binary words, uniform across dimensions. -/
def Binary {Ω : Type*} (input output : Ω → List Bool) : Prop :=
  ∃ (q ct dt cs ds : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapeTM q Bool S),
    ∀ x, M.ComputesInTimeAndSpace (input x) (output x)
      (ct * ((input x).length+1)^dt) (cs * ((input x).length+1)^ds)

variable {Ω : Type*} {n : Ω → ℕ} {c : ∀ x, DirectedMetric (Fin (n x))}
    {s t : ∀ x, Fin (n x)} {l : ∀ x, List (Fin (n x))}

theorem binary_of_runs {I R A B : Type} [Code R] [Code A] {enc : I ↪ List Bool}
    {f : I → R} {z : Ω → I} {g : Ω → A} {out : A → B} {oenc : B ↪ List Bool}
    (hi : ComputableInPolyTime f enc code)
    (h : Runs (fun x => f (z x)) g)
    (ho : ComputableInPolyTime out code oenc) :
    Binary (fun x => enc (z x)) (fun x => oenc (out (g x))) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨time,space,ht,hs,q,S,hS,M,hM⟩ := (ho.comp (ha.comp hi)).exists_bounds
  obtain ⟨ct,dt,hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs,ds,hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  refine ⟨q,ct,dt,cs,ds,S,hS,M,fun x => ?_⟩
  have hw := hM (z x)
  simp only [Function.comp_apply,he] at hw
  exact ⟨hw.1,hw.2.1.mono (hct _),hw.2.2.mono (hcs _)⟩

theorem path_time (h : Runs (fun x => record (c x) (s x) (t x))
    (fun x => (l x).map Fin.val)) :
    Binary (fun x => path (c x) (s x) (t x)) (fun x => answer (l x)) := by
  let z : Ω → (m : ℕ) × (Fin m × Fin m) × DirectedMetric (Fin m) :=
    fun x => ⟨n x,(s x,t x),c x⟩
  have H := binary_of_runs (z := z) (g := fun x => (l x).map Fin.val)
    record_time h output_time
  exact H

theorem tour_time (h : Runs (fun x => tourRecord (c x) (s x))
    (fun x => (l x).map Fin.val)) :
    Binary (fun x => tour (c x) (s x)) (fun x => answer (l x)) := by
  let z : Ω → (m : ℕ) × Fin m × DirectedMetric (Fin m) :=
    fun x => ⟨n x,s x,c x⟩
  have H := binary_of_runs (z := z) (g := fun x => (l x).map Fin.val)
    tourRecord_time h output_time
  exact H

end ATSP.Runtime.MetricTape
