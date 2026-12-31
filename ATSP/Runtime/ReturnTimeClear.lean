/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateTimeTariffs
public import ATSP.Runtime.ReturnTimeThresholds

/-! # Ancestor tests for the original split and the adjusted split -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape
open ATSP.Machine Local Gate Deletion Scaled
open Pricing (number)

variable {m k : ℕ} {S T : Finset (V m)} {a : Amount (V m)} {Y : Prices.Shore S → ℚ}
    {f : Fin k → Node a Y}

def clearFlag (F : Control f T) (i : Fin k) :=
  decide (∀ j, F.Above j i → 1/2 ≤ Local.exit F j false ∧ 1/2 ≤ Local.exit F j true)

theorem clearFlag_iff (F : Control f T) (i : Fin k) : Clear F i ↔ clearFlag F i = true := by
  rw [clearFlag,decide_eq_true_eq]
  rfl

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n l : Ω → ℕ}
    {B D : ∀ u, Finset (V (n u))} {x : ∀ u, Amount (V (n u))}
    {y : ∀ u, Prices.Shore (B u) → ℚ} {w : ∀ u, Fin (l u) → Node (x u) (y u)}
    {G : ∀ u, Control (w u) (D u)} {I J : ∀ u, Fin (l u)}
    {Q : Ω → Finset ℚ}

theorem clear_time (hx : HasGraph e x) (hg : HasRecords e G) (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => clearFlag (G u) (J u)) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  have hp := aboveRecord (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) (J := fun v => J v.w) hg.capture hi hj.capture
  have he (o : Bool) := (masses_time (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) o hx.capture hg.capture hi).2
  have hf := (Runs.const (1/2 : ℚ)).le (he false)
  have hr := (Runs.const (1/2 : ℚ)).le (he true)
  apply ((GateTape.verts (n := l) (countRecords hg)).all
    (fun u i => decide ((G u).Above i (J u) →
      1/2 ≤ Local.exit (G u) i false ∧ 1/2 ≤ Local.exit (G u) i true))
    (hp.imp (hf.conj hr))).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,clearFlag,decide_eq_true_eq]
  exact ⟨fun h i => h i (List.mem_finRange i),fun h i _ => h i⟩

theorem activation_time (o : Bool) (hx : HasGraph e x) (hg : HasRecords e G)
    (hq : HasSet e (fun _ => number) Q) (hj : Runs e (fun u => (J u).val)) :
    Runs e (fun u => enabled (G u) (J u) (Q u) o) := by
  let L := fun u => List.finRange (l u)
  have hi := Runs.item L e (fun _ => Fin.val)
  have hp := aboveRecord (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) (J := fun v => J v.w) hg.capture hi hj.capture
  have he := (masses_time (Ω := Cursor L) (G := fun v => G v.w)
    (I := fun v => v.item) o hx.capture hg.capture hi).2
  have ht := GateTape.low_at_time he (Q := fun v => Q v.w) hq.capture
  apply ((GateTape.verts (n := l) (countRecords hg)).all
    (fun u i => decide ((G u).Above i (J u) → ¬lowAt (Local.exit (G u) i o) (Q u)))
    (hp.imp ht.compl)).congr
  intro u
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,decide_eq_true_eq,enabled]
  exact ⟨fun h i => h i (List.mem_finRange i),fun h i _ => h i⟩

end ATSP.Runtime.OptionTape
