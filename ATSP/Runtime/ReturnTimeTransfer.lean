/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPBinary
public import ATSP.Runtime.ReturnJoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Uniform binary complexity of the two improvement calls

The input path and the tour algorithm have separate runtime bounds.
Relabel each subset for the same numbered tour machine, use the fixed
tolerance twice and compare the final walk to the original LP witness.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.ReturnTime
open ATSP.Machine ATSP.Reduction Cslib.Algorithms.Lean.TSP

variable {Ω : Type} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {s t : ∀ u, Fin (n u)} {c : ∀ u, DirectedMetric (Fin (n u))}
    {l : ∀ u, List (Fin (n u))} {tour : DP.Tours} {ε : ℚ}

theorem walkCost_time (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hl : Runs e (fun u => (l u).map Fin.val)) :
    Runs e (fun u => walkCost (c u).cost (s u) (l u) (t u)) := by
  let v := fun u => (⟨∅,[full (s u) (t u) (l u)]⟩ : Entry (Fin (n u)))
  have hv : Runs e (fun u => DP.row (v u)) := by
    apply ((Runs.const []).pair (hs.pair (hl.append ht.single)).single).congr
    intro u
    simp [v,DP.row,DP.leg,full]
  apply (DP.cost_time hn hc hv).congr
  intro u
  simp [v,bill,Piece.cost,full,Piece.charge_last]

def improvePath (tour : DP.Tours) (ε : ℚ) {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n) :=
  improve c (embed (DP.restrict tour n c)) 5.664071 (Path.tolerance ε) s t

theorem improve_time (htour : DP.TourTime tour) (ε : ℚ)
    (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hl : Runs e (fun u => (l u).map Fin.val)) :
    Runs e (fun u => (improvePath tour ε (c u) (s u) (t u) (l u)).map Fin.val) :=
  DP.step_time (DP.subtime htour) hn hc (DP.limit_time hn (parameter 5.664071 (Path.tolerance ε)))
    (fun _ => DP.limit_bound _ _) hs ht hl

theorem twice_time (htour : DP.TourTime tour) (ε : ℚ)
    (hn : Runs e n) (hc : Runs e (fun u => MetricTape.entries (c u)))
    (hs : Runs e (fun u => (s u).val)) (ht : Runs e (fun u => (t u).val))
    (hl : Runs e (fun u => (l u).map Fin.val)) :
    Runs e (fun u => (Path.improveTwice (c u) (s u) (t u)
      (improvePath tour ε (c u) (s u) (t u)) (l u)).map Fin.val) := by
  have hh := improve_time htour ε hn hc hs ht (improve_time htour ε hn hc hs ht hl)
  apply (((walkCost_time hn hc hs ht hl).le (walkCost_time hn hc hs ht hh)).branch hl hh).congr
  intro u
  unfold Path.improveTwice
  split <;> rfl

abbrev Distinct := {u : DP.PathCase // u.2.1.1 ≠ u.2.1.2}

def SharpTime := Runs (fun u : Distinct => MetricTape.record u.val.2.2 u.val.2.1.1 u.val.2.1.2)
  (fun u => (Return.solve u.val.2.2 u.property).map Fin.val)

def jointPath (tour : DP.Tours) (ε : ℚ) (u : DP.PathCase) :=
  Return.joint u.2.2 (DP.restrict tour u.1 u.2.2) u.2.1.1 u.2.1.2 ε

theorem joint_time (htour : DP.TourTime tour) (ε : ℚ) (hsharp : SharpTime) :
    Runs (fun u : DP.PathCase => MetricTape.record u.2.2 u.2.1.1 u.2.1.2)
      (fun u => (jointPath tour ε u).map Fin.val) := by
  let data := fun u : DP.PathCase => MetricTape.record u.2.2 u.2.1.1 u.2.1.2
  have h := Runs.input data
  have b : Runs data (fun u => decide (u.2.1.1 ≠ u.2.1.2)) :=
    (h.snd.snd.fst.equal h.snd.snd.snd).compl.congr fun _ =>
      by apply Bool.eq_iff_iff.mpr; simp [data,MetricTape.record,Fin.val_inj]
  refine b.split ?_ ?_
  · have hh := Runs.input (fun u : Distinct => data u.val)
    apply (twice_time htour ε (n := fun u : Distinct => u.val.1)
      (s := fun u => u.val.2.1.1) (t := fun u => u.val.2.1.2)
      (c := fun u => u.val.2.2) (l := fun u => Return.solve u.val.2.2 u.property)
      hh.fst hh.snd.fst hh.snd.snd.fst hh.snd.snd.snd hsharp).congr
    intro u
    simp only [jointPath,Return.joint,dite_eq_left u.property]
    rfl
  · apply (Runs.const []).congr
    intro u
    simp only [jointPath,Return.joint,dite_eq_right u.property,List.map_nil]

theorem joint_spec (ho : DP.TourApprox 5.664071 tour) (he : 0 < ε)
    (u : DP.PathCase) (hst : u.2.1.1 ≠ u.2.1.2) :
    let l := jointPath tour ε u
    Guarantee u.2.2 u.2.1.1 u.2.1.2 (5.664071 + ε) l ∧
    Path.Ratio u.2.2 u.2.1.1 u.2.1.2 l ∧
    ∀ x, RealLP.PathFeasible u.2.1.1 u.2.1.2 x →
      ((walkCost u.2.2.cost u.2.1.1 l u.2.1.2 : ℚ) : ℝ) ≤ 8.995130 * RealLP.price u.2.2 x := by
  have ht : 0 < Path.tolerance ε := div_pos he (by linarith)
  have hstep := lemma_ten (s := u.2.1.1) (t := u.2.1.2) (by norm_num : (1:ℚ) ≤ 5.664071)
    ht ((DP.restrict_spec ho u.2.2).oracle (by norm_num))
  obtain ⟨ha,hr⟩ := Return.solve_spec u.2.2 hst
  obtain ⟨hh,hp,hc⟩ := Path.improveTwice_spec hst he hstep ha hr
  simp only [jointPath,Return.joint,dite_eq_left hst]
  refine ⟨⟨hh,fun l hl => ?_⟩,hp,Return.real_ratio hp⟩
  obtain ⟨ham,le⟩ := shortcut_spec u.2.2 hl
  exact (hc _ ham).trans (mul_le_mul_of_nonneg_left le (by linarith))

theorem binary_joint (htour : DP.TourTime tour) (hsharp : SharpTime) (ε : ℚ) :
    MetricTape.Binary (fun u : DP.PathCase => MetricTape.path u.2.2 u.2.1.1 u.2.1.2)
      (fun u => MetricTape.answer (jointPath tour ε u)) :=
  MetricTape.path_time (n := fun u : DP.PathCase => u.1) (c := fun u => u.2.2)
    (s := fun u => u.2.1.1) (t := fun u => u.2.1.2) (l := jointPath tour ε)
    (joint_time htour ε hsharp)

end ATSP.Runtime.ReturnTime
