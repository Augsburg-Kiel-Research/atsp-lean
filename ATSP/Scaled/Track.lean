/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Entry

/-! # Tracing a reserved label back to the first low block -/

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

theorem back_to (src : Tip x b ((f i).zone ∩ M) U)
    (hi : Exposed F H W M i) (m : Marked F W M)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (no : ¬s.Entry i) (res : Local.Reservation (D.p i) b (F.d i))
    (stop : ∀ k, F.Above i k → (D.p k).Only b false)
    (lt : i < j) (hd : Disjoint U (f j).prior)
    (ha : s.flow b a j.castSucc ≠ 0) (hv : inward b a.1 ∈ U)
    (hr : (D.p i).selected (portAt b true a.1) < a.2.val) :
    s.flow b a i.castSucc ≠ 0 := by
  apply Relaxed.back (s.flow b a) _ _ (Fin.castSucc_le_castSucc_iff.mpr lt.le) ha
  intro k hk hk' h
  have le : i ≤ k := hk
  have lt' : k < j := hk'
  rcases le.eq_or_lt with rfl|lt
  · exact s.clear no res (mem_inter.mp (src.subset hv)).2 hr h
  have hn := Disjoint.mono_right (F.schedule.order lt') hd
  cases eq : D.chooseGate k b a with
  | none => exact (s.jump eq).trans_ne h
  | some p =>
    obtain ⟨g,g'⟩ := p
    have hz : inward b a.1 ∈ (f k).zone := (Ledger.hits eq).1
    have above := (Tip.stage src hi m sys lt (Disjoint.mono_right (f k).progress.1 hn) hv hz).1
    have only := stop k above
    obtain ⟨rfl,rfl,_⟩ := single only eq
    exact (disjoint_left.mp hn (s.hit src above.2.2 only eq h hv)
      (mem_union_right _ (by simp))).elim

theorem reached (src : Tip x b ((f i).zone ∩ M) U) (no : ¬s.Entry i)
    (ha : s.flow b a i.castSucc ≠ 0) (hv : inward b a.1 ∈ U) :
    outward b a.1 ∈ U := by
  have hm := src.subset hv
  apply Tip.retreat src hv
  · cases b
    · have h : a.1.1 ∈ (f i).zone ∩ M := hm
      have hz := (mem_inter.mp h).1
      have ht : a.1.2 ∈ (f i).zone := Classical.byContradiction fun hn =>
        ha (s.no_out no (a := a) h hn)
      refine mem_inter.mpr ⟨ht,?_⟩
      by_contra hn
      change a.1.2 ∉ M at hn
      have he := s.internal_equal (a := a) hz ht
      rw [ite_eq_left (mem_inter.mp h).2,ite_eq_right hn] at he
      exact ha he
    · have h : a.1.2 ∈ (f i).zone ∩ M := hm
      obtain ⟨hz,h'⟩ := mem_inter.mp h
      have ht : a.1.1 ∈ (f i).zone := Classical.byContradiction fun hn =>
        no ⟨a,ha,h',hz,hn⟩
      refine mem_inter.mpr ⟨ht,?_⟩
      by_contra hn
      change a.1.1 ∉ M at hn
      have he := s.internal_equal (a := a) ht hz
      rw [ite_eq_right hn,ite_eq_left h'] at he
      exact ha he.symm
  · cases b
    · exact (s.left_ok ha).1.trans_le (s.left_ok ha).2
    · exact (s.right_ok ha).1.trans_le (s.right_ok ha).2

end Observation

end ATSP.Scaled
