/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Pass
import Mathlib.Data.Finset.Max

/-! # Marked lower exits would propagate indefinitely -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

variable {H : Fin n → Prop} {u v : V}
namespace Observation
variable (s : Observation F D M)

def LowerExit (i : Fin n) : Prop :=
  ∃ a : D.Label, s.outs a i.castSucc ≠ 0 ∧ a.1.1 ∈ M ∧
    a.1.1 ∈ (f i).zone ∧ a.1.2 ∉ (f i).zone ∧ a.2.val ≤ F.lower i a.1

def Entry (i : Fin n) : Prop :=
  ∃ a : D.Label, s.ins a i.castSucc ≠ 0 ∧ a.1.2 ∈ M ∧
    a.1.2 ∈ (f i).zone ∧ a.1.1 ∉ (f i).zone

theorem lower_witness {g : Local.G V} {e : D.E}
    (hi : Awake F H i) (P : Policy F D H)
    (he : (D.line.wire e).1 = .inr (i,g)) (hu : s.l e ≠ 0) (hm : D.left e ∈ M)
    (side : ∀ q, 0 < (D.p i).depart q g → q.1 = false ∧ q.2.1 = true) :
    s.LowerExit i := by
  obtain ⟨a,b,k,h,eq,hw⟩ := Ledger.sent he
  obtain ⟨l,_,hg,ht⟩ := Ledger.gate_range h
  obtain ⟨rfl,rfl⟩ : b = false ∧ l = true := side _ hg
  obtain ⟨hv,hn⟩ : a.1.1 ∈ (f i).zone ∧ a.1.2 ∉ (f i).zone := Ledger.hits h
  refine ⟨a,by rw [hw rfl] at hu; exact hu,by rw [eq] at hm; exact hm,hv,hn,?_⟩
  have bound : (D.p i).selected (portAt false true a.1) ≤ F.lower i a.1 := by
    refine ((D.p i).space _).trans_eq ?_
    simp [Local.capacity,Prices.enters,portAt,hv,hn,P.split i hi]
  exact le_trans (show a.2.val ≤ _ from ht) bound

variable (P : Policy F D H)
include P

theorem high_exit (hi : Exposed F H W M i) (he : ¬ H i) : s.LowerExit i := by
  have only := P.high i hi.1.2.1 he
  have hm := hi.1.2.2.resolve_left he
  obtain ⟨e,hw,hu⟩ := s.outgoing _ (s.carries i)
  apply s.lower_witness hi.1.2.1 P hw hu ((s.marked_out hw hu).mpr hm)
  exact fun q h => only.side _ (departure h)

theorem force_exit (hi : Exposed F H W M i) {a : D.Label}
    (ha : s.ins a i.castSucc ≠ 0) (hm : a.1.2 ∈ M)
    (hv : a.1.2 ∈ (f i).zone) (hu : a.1.1 ∉ (f i).zone)
    (hl : a.2.val ≤ F.lower i a.1) : s.LowerExit i := by
  by_cases h : H i
  case neg => exact s.high_exit P hi h
  obtain ⟨_,res,_⟩ := P.low i hi.1.2.1 h
  have le : a.2.val ≤ (D.p i).selected (portAt true true a.1) := by
    simpa [portAt,res.all_in,Local.capacity,Prices.enters,hv,hu,P.split i hi.1.2.1] using hl
  have hn : D.chooseGate i true a ≠ none := Tile.lower _ _ _ _ _ (s.right_ok ha).1 le
  obtain ⟨⟨g,g'⟩,hg⟩ := Option.ne_none_iff_exists'.mp hn
  have ht := (Tile.used (D.p i) (D.pair i) (portAt true true a.1) (portAt true false a.1) (x a.1) hg)
  have ex := res.outside a.1 g (ht.resolve_right fun he =>
    (not_lt.mpr (le.trans (le_sub_iff_add_le.mpr (D.space i true a.1)))) he.2.2).1
  unfold ins at ha
  rw [in_before] at ha
  have hw := (Ledger.head_action hg).1
  obtain ⟨e,he,h'⟩ := s.outgoing _ (s.entered _ _ hw ha)
  have hc := s.joined_ends hw he ha h'
  rw [D.head_site] at hc
  exact s.lower_witness hi.1.2.1 P he h' (hc.mp hm) (fun q => res.to_tail q _ ex)

theorem no_lower_exit (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hi : Exposed F H W M i) : ¬ s.LowerExit i := by
  classical
  intro out
  let L := univ.filter (fun k => Exposed F H W M k ∧ s.LowerExit k)
  obtain ⟨j,hj,hmax⟩ := exists_max_image L (height F H W M)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi,out⟩⟩
  obtain ⟨hj,a,ha,hm,hu,hv,ht⟩ := (mem_filter.mp hj).2
  obtain ⟨hp,hs⟩ := s.left_ok ha
  have hw := F.no_lower_exit hj.1.1 hu (hp.trans_le ht)
  have hc : s.ins a 0 ≠ 0 := ((s.mid (a := a) ((F.owner j).2.1 hu) (hj.1.1.symm ▸ hw)).trans (s.from_output P hj sys hm hu hw)).trans_ne ha
  have hm' := (s.color a hc j ((F.owner j).2.1 hu) (hj.1.1.symm ▸ hw)).mp hm
  obtain ⟨k,hk,hv'⟩ := covers H m sys hw hm'
  have step := hj.rise hk sys hu hv' hv (hp.trans_le hs)
  have hn := disjoint_left.mp (hj.disjoint hk (fun eq => hv (eq.symm ▸ hv'))) hu
  have hw' : a.1.1 ∈ W := hj.1.1 ▸ (F.owner j).2.1 hu
  have hc' := (s.from_input P hk sys hm' hv' hw').symm.trans_ne hc
  have eq : F.lower k = F.lower j := congrArg F.φ (hk.1.1.trans hj.1.1.symm)
  have ex := s.force_exit P hk hc' hm' hv' hn (eq.symm ▸ ht)
  exact step.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,hk,ex⟩))

theorem minimal (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π) :
    ∃ i, Exposed F H W M i ∧ H i ∧ ¬Disjoint (f i).zone M ∧ ¬s.Entry i := by
  classical
  obtain ⟨v,hv,hm⟩ := not_disjoint_iff.mp m.met
  obtain ⟨j,hj,hz⟩ := covers H m sys hv hm
  let L := univ.filter (fun k => Exposed F H W M k ∧ ¬Disjoint (f k).zone M)
  obtain ⟨i,hi,hmin⟩ := exists_min_image L (height F H W M)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj,not_disjoint_iff.mpr ⟨v,hz,hm⟩⟩⟩
  obtain ⟨hi,hd⟩ := (mem_filter.mp hi).2
  have hn := s.no_lower_exit P m sys hi
  refine ⟨i,hi,Classical.byContradiction (fun h => hn (s.high_exit P hi h)),hd,?_⟩
  rintro ⟨a,ha,hm,hv,hu⟩
  have hl := lt_of_not_ge (fun h => hn (s.force_exit P hi ha hm hv hu h))
  obtain ⟨ht,hx⟩ := s.right_ok ha
  have hw := F.no_upper_entry hi.1.1 hv (hl.trans_le hx)
  have hc := (s.from_input P hi sys hm hv hw).trans_ne ha
  have hm' := (s.color a hc i (hi.1.1.symm ▸ hw) ((F.owner i).2.1 hv)).mpr hm
  obtain ⟨k,hk,hz⟩ := covers H m sys hw hm'
  have hn' := disjoint_left.mp (hi.disjoint hk (fun eq => hu (eq.symm ▸ hz))) hv
  have step := hk.rise hi sys hz hv hn' (ht.trans_le hx)
  exact step.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,hk,not_disjoint_iff.mpr ⟨_,hz,hm'⟩⟩))

end Observation

end ATSP.Scaled
