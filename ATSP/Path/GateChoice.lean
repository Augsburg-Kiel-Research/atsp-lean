/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Expectations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The local saving and its lower endpoint averages -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open ATSP.Certificate.Tour ATSP.Certificate.Tour.Table ATSP.Scale.Ports

variable {I O U : Type*} [Fintype I] [Fintype O] {r : Scales.Row}
    {L : Table.Labels I U r} {R : Table.Labels O U r} {G : Table.Geometry U}

def gap (L : Table.Labels I U r) (R : Table.Labels O U r) (G : Table.Geometry U) :=
  avg L.lower fun i => avg R.lower fun j => 1-G.length (L.loc i) (R.loc j)

def delta (L : Table.Labels I U r) (R : Table.Labels O U r) (G : Table.Geometry U) :=
  gap L R G + avg R.lower fun j => avg L.lower fun i => 1-G.length (R.loc j) (L.loc i)

variable (M : Table.Model L R G)

def raw (i j : U) :=
  max (max (M.input i).P (M.output j).P + delta L R G)
    (L.lowGain (G.r i) + R.lowGain (G.t j))

def reduce (i j : U) := min 2 (raw M i j)

def bonus (i j : U) :=
  (point M i).a + (point M j).b + ((M.input i).P + rate*reduce M i j)/2

theorem delta_nn (L : Table.Labels I U r) (R : Table.Labels O U r) (G : Table.Geometry U) :
    0 ≤ delta L R G := by
  have hh (i j) : 0 ≤ 1-G.length i j ∧ 1-G.length i j ≤ 1 :=
    ⟨sub_nonneg.mpr (G.range i j).2,sub_le_self _ (G.range i j).1⟩
  exact add_nonneg
    (avg_range L.lower_law (fun i => avg_range R.lower_law (fun j => hh (L.loc i) (R.loc j)))).1
    (avg_range R.lower_law (fun j => avg_range L.lower_law (fun i => hh (R.loc j) (L.loc i)))).1

theorem port_bound (hb : Bounds r) (i j : U) :
    Cuts (point M i) (point M j) (M.input i).P (M.output j).P
      (L.lowGain (G.r i)) (R.lowGain (G.t j)) (reduce M i j) (min η (delta L R G)) := by
  obtain ⟨hp,_⟩ := (M.input i).P_range (G.r_range i)
  obtain ⟨hq,hq'⟩ := (M.output j).P_range (G.t_range j)
  obtain ⟨hf,hf'⟩ := L.low_range (G.r_range i)
  obtain ⟨hg,hg'⟩ := R.low_range (G.t_range j)
  refine ⟨?_,?_,hp,hq,hq',hf,hg,le_min (by unfold η; norm_num) (delta_nn L R G),
    le_min (by linarith only [hf',hg']) (le_max_right _ _),?_⟩
  · obtain ⟨low,h,_⟩ := (M.input i).rows hb (G.r_range i)
    exact h.trans (add_le_add_right ((mul_le_mul_of_nonneg_right hb.half
      ((M.input i).H_range (G.r_range i)).1).trans
        (by linarith only [low])) _)
  · have v := (M.output j).threshold (G.t_range j)
    have w := v.band_rows hb.half ⟨hg,hg'⟩ v.lo v.last
    linarith only [show 2*(point M j).J + (1-2*Table.rate r.e)*(M.output j).H ≤
      (M.output j).P + (M.output j).P + (1-(M.output j).P)*R.lowGain (G.t j) from w.join,
      mul_nonneg (show 0 ≤ 1-2*Table.rate r.e by linarith only [hb.half])
        ((M.output j).H_range (G.t_range j)).1]
  · exact le_min ((add_le_add hq' (min_le_left _ _)).trans (by unfold η; norm_num))
      ((add_le_add (le_max_right _ _) (min_le_right _ _)).trans (le_max_left _ _))

theorem input_average (M : Table.Model L R G) :
    avg R.lower (fun j => L.lowGain (G.r (R.loc j))) =
      gap L R G - (mean R.lower fun j => point M (R.loc j)).a := by
  rw [gap,commute L.lower R.lower]
  unfold Table.Labels.lowGain Table.Labels.arm
  simp only [mean,point,Geometry.r,avg_sub,avg_const L.lower_law,
    avg_const R.lower_law]
  ring

theorem output_average (M : Table.Model L R G) :
    avg L.lower (fun i => R.lowGain (G.t (L.loc i))) =
      gap L R G - (mean L.lower fun i => point M (L.loc i)).b := by
  unfold Table.Labels.lowGain Table.Labels.arm
  simp only [gap,mean,point,Geometry.t,avg_sub,avg_const R.lower_law,
    avg_const L.lower_law]
  ring

end ATSP.Path.Short
