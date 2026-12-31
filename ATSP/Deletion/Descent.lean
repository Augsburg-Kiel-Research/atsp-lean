/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Capture
import Mathlib.Data.Finset.Max

/-! # Tracing the first compulsory visit out of a stopped subtree -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)


variable {U : Finset V}

theorem back {n : ℕ} (u : Fin (n+1) → ℚ) (a b : Fin (n+1)) (h : a ≤ b) (hb : u b ≠ 0)
    (step : ∀ j : Fin n, a ≤ j.castSucc → j.succ ≤ b → u j.succ ≠ 0 → u j.castSucc ≠ 0) :
    u a ≠ 0 := by
  induction b using Fin.induction with
  | zero => rwa [le_antisymm h (Fin.zero_le _)]
  | succ k ih =>
    rcases h.eq_or_lt with rfl|lt
    · exact hb
    have le : a ≤ k.castSucc := Nat.le_of_lt_succ lt
    exact ih le (step k le le_rfl hb) (fun p hp hk => step p hp (hk.trans Fin.castSucc_lt_succ.le))

theorem back_to (src : Source x ((f i).zone ∩ M) U)
    (hi : Exposed F W M i) (m : Marked F W M)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (low : F.Low i) (lt : i < j) (hd : Disjoint U (f j).prior)
    {a : s.A} (ha : s.ins a j.castSucc ≠ 0) (hv : a.1.2 ∈ U)
    (hr : into (F.lower i) (f i).zone a.1 < a.2.val) :
    s.ins a i.castSucc ≠ 0 := by
  apply back (s.ins a) _ _ (Fin.castSucc_le_castSucc_iff.mpr lt.le) ha
  intro k hk hk' h
  have le : i ≤ k := hk
  have lt' : k < j := hk'
  obtain ⟨hp,hx⟩ := s.right_ok h
  have hn := Disjoint.mono_right (F.schedule.order lt') hd
  cases eq : s.head a k with
  | none => exact (s.input_bypass a k ((s.input_eq _ _).trans eq)).trans_ne h
  | some p =>
    obtain ⟨g,g'⟩ := p
    obtain ⟨⟨hz,_⟩,ht⟩ := s.hcut hp hx eq
    have hs : (f k).zone ⊆ (f i).zone ∧ (s.p k).takeIn a.1 < a.2.val := by
      rcases le.eq_or_lt with rfl|lt
      · exact ⟨Subset.rfl,by rw [((s.rules _).2.1 low).2.1]; exact hr⟩
      have above := (src.stage hi m sys lt (Disjoint.mono_right (f k).progress.1 hn) hv hz).1
      exact ⟨above.2.2,by rw [((s.rules k).2.2 i above low).2.1]; exact hp⟩
    obtain ⟨rfl,rfl,_⟩ := ht.resolve_left (fun h => hs.2.not_ge h.2.2)
    have act := (s.input_eq a k).trans eq
    unfold ins at h
    rw [in_after,← s.after_in] at h
    exfalso
    refine disjoint_left.mp hn (s.reach_out src hs.1 ?_ h ?_) (mem_union_right _ (by simp))
    · rw [Line.after,Line.tap,act]; rfl
    · rwa [Line.site,s.heq]

end Relaxed

end ATSP.Deletion
