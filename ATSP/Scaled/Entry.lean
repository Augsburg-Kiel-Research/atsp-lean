/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Motion

/-! # The first gate reaching a component uses an unreserved wire -/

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

variable {b : Bool} {U : Finset V} {e d : D.E} {w : V} {a : D.Label}

theorem first_port (src : Tip x b ((f i).zone ∩ M) U)
    (sub : (f j).zone ⊆ (f i).zone) (only : (D.p j).Only b false)
    (ht : w ∈ U) (hw : w ∈ ((f j).i :: (f j).l).toFinset) :
    ∃ a : D.Label, s.flow b a j.castSucc ≠ 0 ∧ inward b a.1 ∈ U ∧
      outward b a.1 ∉ (f j).zone ∧ x a.1 - (D.p j).selected (portAt b false a.1) < a.2.val := by
  obtain ⟨e,he,hu⟩ := s.incoming _ (s.required j)
  obtain ⟨d,hd,hv⟩ := s.outgoing _ (s.required j)
  have hm := s.walks j _ hw _ (by simp : (f j).i ∈ ((f j).i :: (f j).l).toFinset)
    (mem_inter.mp (src.subset ht)).2
  have hc : D.right e ∈ M := (s.marked_in (i := j) (by rwa [s.actual only]) hu).mpr hm
  obtain ⟨l,r,hv'⟩ := s.extend_path sub only he hd hu hv hc
  have h := Tip.port src r (List.mem_toFinset.mp (hv' hw)) ht
  cases b
  · obtain ⟨a,o,k,ha,eq,hw⟩ := Ledger.sent hd
    obtain ⟨_,_,rfl,le⟩ := single only ha
    rw [hw rfl] at hv
    change D.left d ∈ U at h
    rw [eq] at h
    exact ⟨a,hv,h,(Ledger.hits ha).2,le⟩
  · obtain ⟨a,o,k,ha,eq,hw⟩ := Ledger.received he
    obtain ⟨_,_,rfl,le⟩ := single only ha
    rw [hw rfl] at hu
    change D.right e ∈ U at h
    rw [eq] at h
    exact ⟨a,hu,h,(Ledger.hits ha).2,le⟩

theorem clear (no : ¬s.Entry i) (res : Local.Reservation (D.p i) b (F.d i))
    (hm : inward b a.1 ∈ M) (hr : (D.p i).selected (portAt b true a.1) < a.2.val)
    (hf : s.flow b a i.succ ≠ 0) : s.flow b a i.castSucc ≠ 0 := by
  cases eq : D.chooseGate i b a with
  | none => exact (s.jump eq).trans_ne hf
  | some p =>
    obtain ⟨g,g'⟩ := p
    have hu := Tile.used (D.p i) (D.pair i) (portAt b true a.1) (portAt b false a.1) (x a.1) eq
    obtain ⟨h,h',_⟩ := hu.resolve_left fun he => hr.not_ge he.2.2
    obtain rfl := res.enter _ _ h
    obtain rfl := res.leave _ _ h'
    obtain ⟨e,d,he,hd,hu,hv,hh⟩ := s.port_after eq hf
    obtain ⟨hn,hn'⟩ := s.quiet no res.boundary he hd hu hv
    rw [← hh] at hm
    cases b
    · exact (hn hm).elim
    · exact (hn' hm).elim

end Observation

end ATSP.Scaled
