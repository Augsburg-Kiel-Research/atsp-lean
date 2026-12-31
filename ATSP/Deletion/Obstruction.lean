/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Descent
import Mathlib.Tactic.Linarith

/-! # The input to the first compulsory visit contradicts source minimality -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)


include s in
theorem impossible (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π) : False := by
  obtain ⟨i,hi,low,met,no⟩ := s.minimal m sys
  obtain ⟨U,src⟩ := source x (not_disjoint_iff_nonempty_inter.mp met)
  have sub : U ⊆ (f i).zone := src.subset.trans inter_subset_left
  have hd := Disjoint.mono_left sub (f i).block.disjoint
  obtain ⟨j,hj,hj'⟩ := F.schedule.first src.ne (Disjoint.mono_right (F.schedule.subset i) hd)
  obtain ⟨w,hu,hw⟩ := not_disjoint_iff.mp hj'
  have walk := (mem_union.mp hw).resolve_left (disjoint_left.mp hj hu)
  rcases lt_trichotomy j i with lt|rfl|lt
  · exact disjoint_left.mp hd hu (F.schedule.order lt hw)
  · obtain ⟨a,ha,hv,hn,_⟩ := s.first_port src Subset.rfl hu walk ((s.rules _).2.1 low).1
    exact no ⟨a,ha,(mem_inter.mp (src.subset hv)).2,sub hv,hn⟩
  have hz := (f j).route.stays w (List.mem_toFinset.mp walk)
  obtain ⟨above,inside⟩ := src.stage hi m sys lt hj hu hz
  obtain ⟨hl,_,_,hp⟩ := (s.rules j).2.2 i above low
  obtain ⟨a,ha,hv,hn,ht⟩ := s.first_port src above.2.2 hu walk hl
  have hr : into (F.lower i) (f i).zone a.1 < a.2.val := by linarith only [ht,hp a.1]
  have hb := s.back_to src hi m sys low lt hj ha hv hr
  have hm := (mem_inter.mp (src.subset hv)).2
  have hin : a.1.1 ∈ (f i).zone := by
    by_contra he
    exact no ⟨a,hb,hm,sub hv,he⟩
  have hw' : a.1.1 ∈ W := hi.1.1 ▸ (F.owner i).2.1 hin
  have hb' := (s.from_input hi sys hm (sub hv) hw').trans_ne hb
  have hq := mem_inter.mpr ⟨hin,(s.color a hb' i ((F.owner i).2.1 hin) ((F.owner i).2.1 (sub hv))).mpr hm⟩
  have hx := s.right_ok hb'
  exact hn (inside (src.closed hq hv (.single ⟨hq,src.subset hv,hx.1.trans_le hx.2⟩)))

end Relaxed

end ATSP.Deletion
