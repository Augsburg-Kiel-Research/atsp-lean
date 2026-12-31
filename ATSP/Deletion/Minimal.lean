/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Follow
import Mathlib.Data.Finset.Max

/-! # The first marked low block has no used marked input -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)


theorem minimal (m : Marked F W M) (sys : Prices.System 0 (Prices.arcCost c) x Y π) :
    ∃ i, Exposed F W M i ∧ F.Low i ∧ ¬Disjoint (f i).zone M ∧ ¬s.Entry i := by
  classical
  obtain ⟨v,hv,hm⟩ := not_disjoint_iff.mp m.met
  obtain ⟨j,hj,hz⟩ := m.cover sys hv hm
  let L := univ.filter (fun k => Exposed F W M k ∧ ¬Disjoint (f k).zone M)
  obtain ⟨i,hi,hmin⟩ := exists_min_image L (height F W M)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj,not_disjoint_iff.mpr ⟨v,hz,hm⟩⟩⟩
  obtain ⟨hi,hd⟩ := (mem_filter.mp hi).2
  have hn := s.no_lower_exit m sys hi
  refine ⟨i,hi,⟨hi.1.2.1,lt_of_not_ge (fun h => hn (s.high_exit hi h))⟩,hd,?_⟩
  rintro ⟨a,ha,hm,hv,hu⟩
  have hl := lt_of_not_ge (fun h => hn (s.force_exit hi ha hm hv hu h))
  obtain ⟨ht,hx⟩ := s.right_ok ha
  have hw := F.no_upper_entry hi.1.1 hv (hl.trans_le hx)
  have hc := (s.from_input hi sys hm hv hw).trans_ne ha
  have hm' := (s.color a hc i (hi.1.1.symm ▸ hw) ((F.owner i).2.1 hv)).mpr hm
  obtain ⟨k,hk,hz⟩ := m.cover sys hw hm'
  have hn' := disjoint_left.mp (hi.disjoint hk (fun eq => hu (eq.symm ▸ hz))) hv
  have step := hk.rise hi sys hz hv hn' (ht.trans_le hx)
  exact step.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,hk,not_disjoint_iff.mpr ⟨_,hz,hm'⟩⟩))

end Relaxed

end ATSP.Deletion
