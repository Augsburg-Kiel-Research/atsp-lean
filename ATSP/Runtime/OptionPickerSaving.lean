/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OptionPickerPorts
public import ATSP.Runtime.EulerProfile

/-! # Computing both double averages and the short action bonus -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace ATSP.Runtime.OptionTape.ShortPick
open ATSP.Machine ATSP.Path ATSP.Certificate.Tour
open Decision (HasGeometry HasLabels Readable model)

variable {Ω : Type} {R A : Type} [Code R] [Code A]
    {I U : Ω → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    {e : Ω → R} {a : ∀ t, I t ↪ A} {b : ∀ t, U t ↪ ℕ}
    {s : Scales.Row} {L W : ∀ t, Table.Labels (I t) (U t) s} {G : ∀ t, Table.Geometry (U t)}
    {i j : ∀ t, U t}

theorem gap_time (hL : HasLabels e a b L) (hW : HasLabels e a b W)
    (hG : HasGeometry e b G) :
    Runs e (fun t => Short.gap (L t) (W t) (G t)) := by
  have h : Readable e a (fun t i => Table.avg (W t).lower fun j =>
      1-(G t).length ((L t).loc i) ((W t).loc j)) := by
    constructor
    intro Γ D inst z f i hz hi
    have d : Readable z (fun t => a (f t)) (fun t j =>
        1-(G (f t)).length ((L (f t)).loc (i t)) ((W (f t)).loc j)) := by
      constructor
      intro Δ C inst' w g j hw hj
      exact (Runs.const 1).sub (hG.length (f ∘ g) (fun u => (L (f (g u))).loc (i (g u)))
        (fun u => (W (f (g u))).loc (j u)) (hz.base hw)
        ((hL.loc.run f i hz hi).base hw) (hW.loc.run (f ∘ g) j (hz.base hw) hj))
    exact (hW.lower.base hz).gain d (hW.all.base hz)
  exact hL.lower.gain h hL.all

theorem reduce_time (hs : Table.Bounds s) (hL : HasLabels e a b L) (hW : HasLabels e a b W)
    (hG : HasGeometry e b G) (hi : Runs e (fun t => b t (i t))) (hj : Runs e (fun t => b t (j t))) :
    Runs e (fun t => Short.reduce (model hs (L t) (W t) (G t)) (i t) (j t)) := by
  have h := (gap_time hL hW hG).add (gap_time hW hL hG)
  have f := hG.r (i := i) hi
  have g := hG.t (i := j) hj
  exact (Runs.const 2).min ((((hL.high f f).max (hW.high g g)).add h).max
    ((hL.low f).add (hW.low g)))

theorem bonus_time (hs : Table.Bounds s) (hL : HasLabels e a b L) (hW : HasLabels e a b W)
    (hG : HasGeometry e b G) (hi : Runs e (fun t => b t (i t))) (hj : Runs e (fun t => b t (j t))) :
    Runs e (fun t => Short.bonus (model hs (L t) (W t) (G t)) (i t) (j t)) := by
  have f := hG.r (i := i) hi
  have p := (Runs.const 1).sub (hG.inMax.get i hi)
  have q := (Runs.const 1).sub (hG.outMax.get j hj)
  have r := reduce_time (i := i) (j := j) hs hL hW hG hi hj
  exact (p.add q).add (((hL.high f f).add ((Runs.const Short.rate).mul r)).div (.const 2))

end ATSP.Runtime.OptionTape.ShortPick
