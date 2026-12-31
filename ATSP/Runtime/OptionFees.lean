/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionFeesAdjusted
public import ATSP.Runtime.OptionPickerProject

/-! # The complete short-path tariff machine on the subdivided input -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine Rank Local Prices Deletion
open Return (Saved)
open Return.Schedule (AllSaved)
open BoxLP ShortPick

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {x φ : ∀ t, Amount (V (n t))} {S T : ∀ t, Finset (V (n t))}
    {A : ∀ t, Finset (Finset (V (n t)))} {As : ∀ t, List (Finset (V (n t)))}
    {d : Ω → ℚ} {v : ∀ t, V (n t)} {l L : ∀ t, List (V (n t))}
    {edge : ∀ t, V (n t) → V (n t) → ℚ} {book : Ω → Pricing.Ledger}
    {Y : ∀ t, Prices.Shore ({none} : Finset (V (n t))) → ℚ}
    {φ₀ : ∀ t, Process.Flow (V (n t))}
    {z : ∀ t, Return.Schedule.Result (Saved (x := x t) (Y := Y t)) (S t) (φ₀ t) (fun _ _ => true)}
    {I : ∀ t, Fin (z t).n} {Q : Ω → Finset ℚ}

attribute [local irreducible] Optimize.adjusted ShortPick.trial

theorem short_fee_time (full : ∀ t i, i ∈ L t) (ho : HasOrder e L)
    (hx : HasGraph e x) (ha : HasShores e As)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j)
    (hz : ∀ t, AllSaved (faithful (L t) (full t) (x t) (edge t) (As t) (book t) (Y t)) (z t))
    (hf : HasRecords e (fun t => (z t).F))
    (hg : HasRecords e (fun t => Optimize.adjusted (solver standard) (correct standard) (z t).F))
    (hi : Runs e (fun t => (I t).val))
    (hq : HasSet e (fun _ => Pricing.number) Q) (o : Bool) :
    Runs e (fun t => shortFees (L t) (As t) (edge t) (z t) (I t) (Q t) o) := by
  let G := fun t => Optimize.adjusted (solver standard) (correct standard) (z t).F
  have r := readRecord hf hi
  have hs : HasVertices e (fun t => ((z t).f (I t)).prior) := r.fst
  have ht : HasVertices e (fun t => ((z t).f (I t)).zone) := r.snd.fst
  have hφ : HasGraph e (fun t => (z t).F.lower (I t)) := hx.fst.pair r.snd.snd.snd.fst
  have h := clear_time hx hf hi
  have hy := transpose_time hx
  have hψ := transpose_time (difference_time hx hφ)
  have f := h.test.conj (large_time ho hx hφ ht hb he).test
  have g := h.test.conj (large_time ho hy hψ ht hb he).test
  have a := (trial_time full ho hx hφ ha hb he hs ht hq o).snd
  have b := (trial_time full ho hy hψ ha hb he hs ht hq (!o)).snd
  have k := ordinaryRates_time (G := G) o ho hx hb he hg hq hi
  exact (f.branch a (g.branch b k)).congr (fun t => shortFees_eq (z := z t)
    (full t) (hz t) (I t) (Q t) o)

theorem short_fees_time (full : ∀ t i, i ∈ L t) (ho : HasOrder e L)
    (hx : HasGraph e x) (ha : HasShores e As)
    (hb : Runs e book) (he : ∀ t i j, Pricing.tollAt (book t) (vertex (n t) i) (vertex (n t) j) = edge t i j)
    (hz : ∀ t, AllSaved (faithful (L t) (full t) (x t) (edge t) (As t) (book t) (Y t)) (z t))
    (hf : HasRecords e (fun t => (z t).F))
    (hg : HasRecords e (fun t => Optimize.adjusted (solver standard) (correct standard) (z t).F)) :
    GateTape.FeesTime e (fun t => shortFees (L t) (As t) (edge t) (z t)) := by
  intro Γ C inst u p P o hu hq
  let M := fun t => List.finRange (z (p t)).n
  let a := fun t (i : Fin (z (p t)).n) => i.val
  let f := fun t : Cursor M => p t.w
  have k : Runs (read M u a) (fun t => e (f t)) := hu.capture (l := M) (a := a)
  have hv := GateTape.verts (n := fun t => (z (p t)).n) ((countRecords hg).base (p := p) hu)
  exact hv.map (fun t i => shortFees (L (p t)) (As (p t)) (edge (p t)) (z (p t)) i (P t) o)
    (short_fee_time (e := read M u a) (z := fun t => z (f t))
      (L := fun t => L (f t)) (As := fun t => As (f t)) (edge := fun t => edge (f t))
      (I := fun t => t.item) (Q := fun t => P t.w) (fun t => full (f t))
      (ho.base k) (hx.base k) (ha.base k) (hb.base k) (fun t => he (f t)) (fun t => hz (f t))
      (hf.base k) (hg.base k) (Runs.item _ _ _) hq.capture o)

end ATSP.Runtime.OptionTape
