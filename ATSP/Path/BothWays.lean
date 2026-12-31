/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ForwardPay
public import ATSP.Certificate.PathBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Comparison of the two directions (Lemma 21) -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {f g : V → ℚ} {C : Chain hx R}

theorem Forward.one_way (B : Forward C Y d 2.807 f)
    (hr : Representatives x R) (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d f g) (hd : Internal Y d) (T : Table x Y) :
    OneWay (∑ v ∈ R, g v) (∑ v ∈ R, f v) (price c.cost x) (π t - π s)
      (∑ v ∈ R, T.diameter v) (netSaving C Y d 2.807 (B.selected T) B.y) := by
  choose a A hin using fun v => extremes (entryPorts hx v).trim.nonempty
    (enterAdj Y π : Entrances hx v → ℚ)
  choose b E hout using fun v => extremes (exitPorts hx v).trim.nonempty
    (exitAdj Y π : Exits hx v → ℚ)
  have hk : (0:ℚ) ≤ 2.807 := by norm_num
  have he := (range_bounds hr hx H T hin hout).2
  choose L U hm using fun v : R => extremes (entryPorts hx v.val).trim.nonempty (B.trials v).height
  let J (v : R) := U v - L v
  have hs := sum_le_sum (s := univ) (fun v _ => B.local_bound H peaks hd v (hin _) (hm v))
  simp only [sum_add_distrib,← mul_sum] at hs
  rw [sum_coe_sort R (innerCost x c),sum_coe_sort R (fun v => A v - a v)] at hs
  have avg := sum_le_sum (s := univ) (fun v _ => B.average peaks hk H.nonneg v)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_coe_sort R f,sum_coe_sort R g] at avg
  have hh (v : R) : U (C.next v) ≤ T.diameter (C.next v).val + (T.diameter v.val - f v.val) := by
    obtain ⟨j,hj⟩ := (hm (C.next v)).max
    exact hj.symm.trans_le (B.height_le peaks T hd H.nonneg v j)
  have hu : (∑ v, U v) ≤ 2 * (∑ v ∈ R, T.diameter v) - ∑ v ∈ R, f v := by
    have hsum := sum_le_sum (s := univ) (fun v _ => hh v)
    rw [Equiv.sum_comp C.next U,sum_add_distrib,sum_sub_distrib,
      Equiv.sum_comp C.next (fun v => T.diameter v.val),sum_coe_sort R T.diameter,
      sum_coe_sort R f] at hsum
    linarith
  have hr' (v : R) : (2.807 + 1) * J v ≤ (B.trials v).saving + f v.val + U v := by
    obtain ⟨i,hi⟩ := (hm v).min
    obtain ⟨j,hj⟩ := (hm v).max
    rw [show J v = U v - L v from rfl,← hi,← hj]
    exact (B.trials v).range_le hk (fun _ => half_nonneg H.nonneg _) _ _
  have hj := sum_le_sum (s := univ) (fun v _ => hr' v)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_coe_sort R f] at hj
  refine one_way_arithmetic avg ?_ hu (J := ∑ v, J v)
    (by linarith only [hj,hu]) (B.actual peaks T hd H.nonneg hk)
  unfold J
  linarith [inner_sum hr hx c]

open Certificate.PathBound in
theorem two_directions {F G P p D X Y S : ℚ}
    (hx : OneWay F G P p D X) (hy : OneWay G F P p D Y)
    (hx' : X ≤ S) (hy' : Y ≤ S) :
    (L - Certificate.PathBound.C) * S ≥
      Certificate.PathBound.C * (F + G) - P + ρ * p - J * D := by
  unfold OneWay at hx hy
  unfold L Certificate.PathBound.C J K B ρ
  linarith

/-- Lemma 21. The common comparison value S may also dominate savings from
other candidates. The two sets of portions need not coincide. -/
theorem both_ways (hr : Representatives x R) (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d f g) (hd : Internal Y d) (T : Table x Y)
    (b : Backward C Y d 2.807 g) (a : Forward C Y d 2.807 f)
    {S : ℚ} (hb : netSaving C Y d 2.807 (b.selected T) b.y ≤ S)
    (ha : netSaving C Y d 2.807 (a.selected T) a.y ≤ S) :
    let F := ∑ v ∈ R, f v
    let G := ∑ v ∈ R, g v
    let D := ∑ v ∈ R, T.diameter v
    let p := π t - π s
    (Certificate.PathBound.L - Certificate.PathBound.C) * S ≥
      Certificate.PathBound.C * (F + G) - price c.cost x + Certificate.PathBound.ρ * p -
      Certificate.PathBound.J * D :=
  two_directions (b.one_way hr H peaks hd T) (a.one_way hr H peaks hd T) hb ha

end ATSP.Path
