/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerModel
public import ATSP.Runtime.EulerFormula

/-! # Entry computation by two marginal means, with no product of port spaces -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 850000
@[expose] public section
namespace ATSP.Runtime.Decision
open ATSP.Machine ATSP.Certificate.Tour ATSP.Certificate.Tour.Table

variable {Ω : Type} {R A : Type} [ATSP.Machine.Code R] [ATSP.Machine.Code A]
    {I V : Ω → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    {e : Ω → R} {a : ∀ t, I t ↪ A} {b : ∀ t, V t ↪ ℕ}
    {s : Scales.Row} {L W : ∀ t, Labels (I t) (V t) s} {G : ∀ t, Geometry (V t)}
    {i j x y : ∀ t, V t} {p : Ω → ℚ}

theorem profile_time (hs : Bounds s) (hL : HasLabels e a b L) (hW : HasLabels e a b W)
    (hG : HasGeometry e b G) (hx : Runs e (fun t => b t (x t)))
    (hy : Runs e (fun t => b t (y t))) (hi : Runs e (fun t => b t (i t))) :
    HasProfile e (fun t => (model hs (L t) (W t) (G t)).value (x t) (y t) (i t)) := by
  have r := hG.r (i := i) hi
  have u := hG.t (i := i) hi
  have m := hG.r (i := y) hy
  have q := hG.t (i := x) hx
  intro k
  fin_cases k
  · exact (Runs.const 1).sub (hG.inMax.get i hi)
  · exact (Runs.const 1).sub (hG.outMax.get i hi)
  · exact hL.whole r
  · exact hW.whole u
  · exact hL.high r r
  · exact hW.high u u
  · exact hL.high u u
  · exact hL.low r
  · exact hW.low r
  · exact hW.low u
  · exact hL.low u
  · exact hL.high r m
  · exact hL.high u m
  · exact hW.high r q
  · exact hW.high u q
  · exact hL.reduced r
  · exact hW.reduced u

theorem mean_time (hs : Bounds s) (hL : HasLabels e a b L) (hW : HasLabels e a b W)
    (hG : HasGeometry e b G) (hx : Runs e (fun t => b t (x t)))
    (hy : Runs e (fun t => b t (y t))) {F : ∀ t, Labels (I t) (V t) s}
    (hF : HasLabels e a b F) :
    HasProfile e (fun t => Profile.mean (F t).lower fun j =>
      (model hs (L t) (W t) (G t)).value (x t) (y t) ((F t).loc j)) := by
  intro k
  have h : Readable e a (fun t j => ((model hs (L t) (W t) (G t)).value
      (x t) (y t) ((F t).loc j)).data k) := by
    constructor
    intro Γ D inst z f i hz hi
    exact profile_time (x := fun t => x (f t)) (y := fun t => y (f t))
      (i := fun t => (F (f t)).loc (i t)) hs
      (hL.base hz) (hW.base hz) (hG.base hz)
      (hx.base hz) (hy.base hz) (hF.loc.run f i hz hi) k
  exact hF.lower.gain h hF.all

private theorem point_by_means {a b : Ω → Profile}
    (ha : HasProfile e a) (hb : HasProfile e b) (k : ℕ) :
    Runs e (fun t => assign 0 0 (fun loc => match loc with
      | .centre .u => a t
      | .centre .t => b t
      | _ => ⟨0⟩) k) := by
  simp only [assign]
  by_cases h : k = 0
  · simp only [h,ite_true]
    exact .const 1
  by_cases j : k = 1
  · simp only [j,ite_true,one_ne_zero,ite_false]
    exact .const 0
  by_cases l : k = 2
  · simp only [ite_eq_right h,ite_eq_right j,ite_eq_left l]
    exact .const 0
  simp only [ite_eq_right h,ite_eq_right j,ite_eq_right l]
  cases locate ((k-3)/17) with
  | before _ | after _ => exact .const 0
  | centre n => cases n <;> first | exact ha _ | exact hb _ | exact .const 0

theorem entry_time (hs : Bounds s) (hL : HasLabels e a b L) (hW : HasLabels e a b W)
    (hG : HasGeometry e b G) (hx : Runs e (fun t => b t (x t)))
    (hy : Runs e (fun t => b t (y t))) (hi : Runs e (fun t => b t (i t)))
    (hj : Runs e (fun t => b t (j t))) (hp : Runs e p) (r : ArmChoice) (k : Table.Code) :
    Runs e (fun t => entry (model hs (L t) (W t) (G t)) (p t) (i t) (j t)
      (x t) (y t) r k) := by
  have h := point_by_means (mean_time hs hL hW hG hx hy hL) (mean_time hs hL hW hG hx hy hW)
  exact score_time s h (profile_time hs hL hW hG hx hy hi)
    (profile_time hs hL hW hG hx hy hj) r k hp

end ATSP.Runtime.Decision
