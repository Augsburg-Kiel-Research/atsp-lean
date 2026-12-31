/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Bypass
import Mathlib.Tactic.Linarith

/-! # Following lower labels in a closed cut -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)


def LowerExit (i : Fin n) : Prop :=
  ∃ a : s.A, s.outs a i.castSucc ≠ 0 ∧ a.1.1 ∈ M ∧
    a.1.1 ∈ (f i).zone ∧ a.1.2 ∉ (f i).zone ∧ a.2.val ≤ F.lower i a.1

def Entry (i : Fin n) : Prop :=
  ∃ a : s.A, s.ins a i.castSucc ≠ 0 ∧ a.1.2 ∈ M ∧
    a.1.2 ∈ (f i).zone ∧ a.1.1 ∉ (f i).zone

theorem high_exit (hi : Exposed F W M i) (he : 1/2 ≤ F.e i) : s.LowerExit i := by
  obtain ⟨hl,hn,_⟩ := (s.rules i).1 hi.1.2.1 he
  have hm := hi.1.2.2.resolve_left he.not_gt
  obtain ⟨e,he,h⟩ := s.outgoing _ (s.required i)
  obtain ⟨a,ha,hc,hu,hv,ht⟩ := s.exit_witness (i := i) (k := 0) (.inr hn)
    ⟨e,he,h,(s.mandatory_out i he h).mpr hm⟩ (by decide)
  exact ⟨a,ha,hc,hu,hv,(ht.resolve_left (by simp)).2.trans (hl _)⟩

theorem low_exit (hi : F.Low i) {a : s.A}
    (ha : s.ins a i.castSucc ≠ 0) (hm : a.1.2 ∈ M)
    (hv : a.1.2 ∈ (f i).zone) (hu : a.1.1 ∉ (f i).zone)
    (hl : a.2.val ≤ F.lower i a.1) : s.LowerExit i := by
  obtain ⟨_,hin,hout,_⟩ := (s.rules i).2.1 hi
  have sel : a.2.val ≤ (s.p i).takeIn a.1 := by simpa [hin,into,hv,hu] using hl
  have h : s.line.action a (Fin.natAdd n i) = some ((i,1),(i,2)) :=
    (s.input_eq a i).trans (ite_eq_left sel)
  unfold ins at ha
  rw [in_before] at ha
  have hw : (s.line.wire (a,(Fin.natAdd n i).castSucc)).2 = .inr (i,1) := by
    rw [Line.before,Line.tap,h]; rfl
  have hz := s.entered _ _ hw ha
  obtain ⟨e,he,he'⟩ := s.outgoing _ hz
  have hh : s.line.right (Layout.center n) (a,(Fin.natAdd n i).castSucc) ∈ M ↔
      s.line.left (Layout.center n) e ∈ M := (s.joined _ hz _ _ hw he ha he').1
  rw [s.heq] at hh
  obtain ⟨d,hd,hc,hu',hv',ht⟩ := s.exit_witness (i := i) (k := 1) (.inl rfl)
    ⟨e,he,he',hh.mp hm⟩ (by decide)
  exact ⟨d,hd,hc,hu',hv',((ht.resolve_right (by simp)).2.trans (hout _)).trans
    (away_bound (F.split _).nonneg _).2⟩

theorem force_exit (hi : Exposed F W M i) {a : s.A}
    (ha : s.ins a i.castSucc ≠ 0) (hm : a.1.2 ∈ M)
    (hv : a.1.2 ∈ (f i).zone) (hu : a.1.1 ∉ (f i).zone)
    (hl : a.2.val ≤ F.lower i a.1) : s.LowerExit i := by
  rcases le_or_gt (1/2) (F.e i) with h|h
  · exact s.high_exit hi h
  exact s.low_exit ⟨hi.1.2.1,h⟩ ha hm hv hu hl

theorem no_lower_exit (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hi : Exposed F W M i) : ¬ s.LowerExit i := by
  classical
  intro out
  let L := univ.filter (fun k => Exposed F W M k ∧ s.LowerExit k)
  obtain ⟨j,hj,hmax⟩ := exists_max_image L (height F W M)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi,out⟩⟩
  obtain ⟨hj,a,ha,hm,hu,hv,ht⟩ := (mem_filter.mp hj).2
  obtain ⟨hp,hs⟩ := s.left_ok ha
  have hw := F.no_lower_exit hj.1.1 hu (hp.trans_le ht)
  have hc : s.ins a 0 ≠ 0 := ((s.mid (a := a) ((F.owner j).2.1 hu) (hj.1.1.symm ▸ hw)).trans (s.from_output hj sys hm hu hw)).trans_ne ha
  have hm' := (s.color a hc j ((F.owner j).2.1 hu) (hj.1.1.symm ▸ hw)).mp hm
  obtain ⟨k,hk,hv'⟩ := m.cover sys hw hm'
  have step := hj.rise hk sys hu hv' hv (hp.trans_le hs)
  have hn := disjoint_left.mp (hj.disjoint hk (fun eq => hv (eq.symm ▸ hv'))) hu
  have hw' : a.1.1 ∈ W := hj.1.1 ▸ (F.owner j).2.1 hu
  have hc' := (s.from_input hk sys hm' hv' hw').symm.trans_ne hc
  have eq : F.lower k = F.lower j := congrArg F.φ (hk.1.1.trans hj.1.1.symm)
  have ex := s.force_exit hk hc' hm' hv' hn (eq.symm ▸ ht)
  exact step.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,hk,ex⟩))

end Relaxed

end ATSP.Deletion
