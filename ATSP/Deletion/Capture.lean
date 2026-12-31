/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Source
public import ATSP.Deletion.Minimal

/-! # The compulsory inputs and outputs of a source component -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)


variable {U : Finset V}

theorem gate_path {e d : s.E} (he : (s.line.wire e).2 = .inr (j,0))
    (hd : (s.line.wire d).1 = .inr (j,0)) (h : s.right e ≠ 0) (h' : s.left d ≠ 0)
    (sub : (f j).zone ⊆ (f i).zone) (hm : (f j).i ∈ M) :
    ∃ l, Path.Route x ((f i).zone ∩ M) (s.line.right (Layout.center n) e)
        (s.line.left (Layout.center n) d) l ∧
        ((f j).i :: (f j).l).toFinset ⊆ (s.line.right (Layout.center n) e :: l).toFinset := by
  obtain ⟨l,r,ht,hc⟩ := (s.joined _ (s.required j) _ _ he hd h h').2.2
  have ha := (s.mandatory_in j he h).mpr hm
  exact ⟨l,⟨r.walk,fun u hu => mem_inter.mpr ⟨sub (r.stays u hu),(hc u hu).mp ha⟩⟩,ht⟩

theorem reach_in (src : Source x ((f i).zone ∩ M) U)
    (sub : (f j).zone ⊆ (f i).zone)
    {w : V} (hu : w ∈ U) (hw : w ∈ ((f j).i :: (f j).l).toFinset)
    {e : s.E} (he : (s.line.wire e).2 = .inr (j,0)) (h : s.right e ≠ 0) :
    s.line.right (Layout.center n) e ∈ U := by
  obtain ⟨d,hd,h'⟩ := s.outgoing _ (s.required j)
  have hm := s.walks j _ hw _ (by simp : (f j).i ∈ ((f j).i :: (f j).l).toFinset)
    (mem_inter.mp (src.subset hu)).2
  obtain ⟨l,r,ht⟩ := s.gate_path he hd h h' sub hm
  exact src.start r (List.mem_toFinset.mp (ht hw)) hu

theorem reach_out (src : Source x ((f i).zone ∩ M) U)
    (sub : (f j).zone ⊆ (f i).zone)
    {d : s.E} (hd : (s.line.wire d).1 = .inr (j,0)) (h' : s.left d ≠ 0)
    (hu : s.line.left (Layout.center n) d ∈ U) : (f j).i ∈ U := by
  obtain ⟨e,he,h⟩ := s.incoming _ (s.required j)
  have hm := (s.mandatory_out j hd h').mp (mem_inter.mp (src.subset hu)).2
  obtain ⟨l,r,ht⟩ := s.gate_path he hd h h' sub hm
  exact src.entire r hu _ (List.mem_toFinset.mp (ht (by simp)))

theorem first_port (src : Source x ((f i).zone ∩ M) U)
    (sub : (f j).zone ⊆ (f i).zone)
    {w : V} (hu : w ∈ U) (hw : w ∈ ((f j).i :: (f j).l).toFinset)
    (hz : (s.p j).leave = 0) :
    ∃ a : s.A, s.ins a j.castSucc ≠ 0 ∧ a.1.2 ∈ U ∧ a.1.1 ∉ (f j).zone ∧
      x a.1 - (s.p j).enter a.1 < a.2.val := by
  have hm := s.walks j _ hw _ (by simp : (f j).i ∈ ((f j).i :: (f j).l).toFinset)
    (mem_inter.mp (src.subset hu)).2
  obtain ⟨a,ha,_,_,hn,ht⟩ := s.entry_witness hz hm
  have hb := (s.p j).spaceIn a.1
  have h : s.line.action a (Fin.natAdd n j) = some ((j,0),(j,0)) := by
    rw [s.input_eq]
    change (if a.2.val ≤ (s.p j).takeIn a.1 then some ((j,1),(j,2)) else
      if x a.1 - (s.p j).enter a.1 < a.2.val then some ((j,0),(j,0)) else none) = some ((j,0),(j,0))
    rw [ite_eq_right (by linarith only [ht,hb.2.2] : ¬ a.2.val ≤ (s.p j).takeIn a.1),ite_eq_left ht]
  refine ⟨a,ha,?_,hn,ht⟩
  unfold ins at ha
  rw [in_before] at ha
  rw [← s.heq a j]
  apply s.reach_in src sub hu hw _ ha
  rw [Line.before,Line.tap,h]; rfl

end Relaxed

end ATSP.Deletion
