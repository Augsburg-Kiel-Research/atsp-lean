/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Track
import Mathlib.Tactic.Linarith

/-! # Connectivity of all compatible scaled networks -/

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

include s in
theorem impossible (P : Policy F D H) (m : Marked F W M)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π) : False := by
  obtain ⟨i,hi,low,met,no⟩ := s.minimal P m sys
  obtain ⟨b,res,stop⟩ := P.low i hi.1.2.1 low
  obtain ⟨U,src⟩ := source (direction x b) (not_disjoint_iff_nonempty_inter.mp met)
  have sub : U ⊆ (f i).zone := src.subset.trans inter_subset_left
  have hd := Disjoint.mono_left sub (f i).block.disjoint
  obtain ⟨j,hj,hj'⟩ := F.schedule.first src.ne (Disjoint.mono_right (F.schedule.subset i) hd)
  obtain ⟨w,hu,hw⟩ := not_disjoint_iff.mp hj'
  have walk := (mem_union.mp hw).resolve_left (disjoint_left.mp hj hu)
  rcases lt_trichotomy j i with lt|rfl|lt
  · exact disjoint_left.mp hd hu (F.schedule.order lt hw)
  · exact s.unmarked no res (s.walks _ _ walk _ (by simp) (mem_inter.mp (src.subset hu)).2)
  have hz := (f j).route.stays w (List.mem_toFinset.mp walk)
  obtain ⟨above,inside⟩ := Tip.stage src hi m sys lt hj hu hz
  obtain ⟨_,only,hp⟩ := stop j above
  obtain ⟨a,ha,hv,hn,ht⟩ := s.first_port src above.2.2 only hu walk
  have he : (D.p j).selected (portAt b false a.1) ≤
      x a.1 - (D.p i).selected (portAt b true a.1) := by
    cases b
    · exact hp a.1.swap
    · exact hp a.1
  have hr : (D.p i).selected (portAt b true a.1) < a.2.val := by linarith only [ht,he]
  have hb := s.back_to src hi m sys no res (fun k h => (stop k h).2.1) lt hj ha hv hr
  exact hn (inside (s.reached src no hb hv))

open Attachment

include s in
theorem uniform (P : Policy F D H) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hs : Uniform M S) : Uniform M univ := by
  by_contra hn
  obtain ⟨W,hm|hm⟩ := marked F hn hs s.walks
  · exact s.impossible P hm sys
  · exact s.flip.impossible P hm sys

end Observation

end ATSP.Scaled
