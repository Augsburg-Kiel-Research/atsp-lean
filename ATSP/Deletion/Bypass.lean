/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Witness
import Mathlib.Tactic.Linarith

/-! # Marked labels travel unchanged past an unmarked compulsory gate -/

@[expose] public section
namespace ATSP.Deletion
open Finset Network Network.Portions Network.Stages
variable {V : Type*} [DecidableEq V] [Fintype V] {B S W M : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n}

namespace Relaxed
variable (s : Relaxed F M)


theorem step_in {a : s.A} (hm : a.1.2 ∈ M)
    (skip : a.1.2 ∈ (f j).zone → a.1.1 ∉ (f j).zone →
      a.2.val > (s.p j).takeIn a.1 ∧ (f j).i ∉ M) :
    s.ins a j.castSucc = s.ins a j.succ := by
  by_cases zero : s.ins a j.castSucc = 0 ∧ s.ins a j.succ = 0
  · exact zero.1.trans zero.2.symm
  have act : s.ins a j.castSucc ≠ 0 ∨ s.ins a j.succ ≠ 0 := not_and_or.mp zero
  have hv := act.elim (fun h => s.right_ok h) (fun h => s.right_ok h)
  cases eq : s.head a j with
  | none => exact s.input_bypass a j ((s.input_eq _ _).trans eq)
  | some p =>
    obtain ⟨g,g'⟩ := p
    obtain ⟨⟨hz,hn⟩,ht⟩ := s.hcut hv.1 hv.2 eq
    obtain ⟨hs,hu⟩ := skip hz hn
    obtain ⟨rfl,rfl,_⟩ := ht.resolve_left (fun h => hs.not_ge h.2.2)
    have h := (s.input_eq a j).trans eq
    apply False.elim
    apply hu
    rcases act with ha|ha
    · unfold ins at ha
      rw [in_before] at ha
      apply (s.mandatory_in j _ ha).mp
      · rwa [s.heq]
      · rw [Line.before,Line.tap,h]; rfl
    · unfold ins at ha
      rw [in_after,← s.after_in] at ha
      apply (s.mandatory_out j _ ha).mp
      · rwa [Line.site,s.heq]
      · rw [Line.after,Line.tap,h]; rfl

theorem step_out {a : s.A} (hm : a.1.1 ∈ M)
    (skip : a.1.1 ∈ (f j).zone → a.1.2 ∉ (f j).zone →
      (s.p j).takeOut = 0 ∧ (f j).i ∉ M) :
    s.outs a j.castSucc = s.outs a j.succ := by
  by_cases zero : s.outs a j.castSucc = 0 ∧ s.outs a j.succ = 0
  · exact zero.1.trans zero.2.symm
  have act : s.outs a j.castSucc ≠ 0 ∨ s.outs a j.succ ≠ 0 := not_and_or.mp zero
  have hv := act.elim (fun h => s.left_ok h) (fun h => s.left_ok h)
  cases eq : s.tail a j with
  | none => exact s.output_bypass a j ((s.output_eq _ _).trans eq)
  | some p =>
    obtain ⟨g,g'⟩ := p
    obtain ⟨⟨hz,hn⟩,ht⟩ := s.tcut hv.1 hv.2 eq
    obtain ⟨hs,hu⟩ := skip hz hn
    obtain ⟨rfl,rfl,_⟩ := ht.resolve_left (fun h => hv.1.not_ge (by simpa only [hs, Pi.zero_apply] using h.2.2))
    have h := (s.output_eq a j).trans eq
    apply False.elim
    apply hu
    rcases act with ha|ha
    · unfold outs at ha
      rw [out_before] at ha
      apply (s.mandatory_out j _ ha).mp
      · rwa [Line.site,s.teq]
      · rw [Line.after,Line.tap,h]; rfl
    · unfold outs at ha
      rw [out_after,s.after_out] at ha
      apply (s.mandatory_in j _ ha).mp
      · rwa [s.teq]
      · rw [Line.before,Line.tap,h]; rfl

theorem travel {m : ℕ} (u : Fin (m+1) → ℚ) (a b : Fin (m+1)) (h : a ≤ b)
    (step : ∀ j : Fin m, a ≤ j.castSucc → j.succ ≤ b → u j.castSucc = u j.succ) :
    u a = u b := by
  induction b using Fin.induction with
  | zero => rw [le_antisymm h (Fin.zero_le _)]
  | succ k ih =>
    rcases h.eq_or_lt with rfl|lt
    · rfl
    have le : a ≤ k.castSucc := Nat.le_of_lt_succ lt
    exact (ih le (fun p hp hk => step p hp (hk.trans Fin.castSucc_lt_succ.le))).trans
      (step k le le_rfl)

theorem from_input {a : s.A} (hi : Exposed F W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hm : a.1.2 ∈ M) (hz : a.1.2 ∈ (f i).zone) (hw : a.1.1 ∈ W) :
    s.ins a 0 = s.ins a i.castSucc := by
  by_cases h : s.ins a 0 = 0 ∧ s.ins a i.castSucc = 0
  · exact h.1.trans h.2.symm
  have ht := (not_and_or.mp h).elim (fun h => (s.right_ok h).1) (fun h => (s.right_ok h).1)
  apply travel (s.ins a) _ _ (Fin.zero_le _)
  intro j _ hj
  apply s.step_in hm
  intro hu hv
  obtain ⟨ha,he,hn⟩ := hi.ignore_cut sys (show j < i from hj) hz hu hw hv
  exact ⟨by rw [((s.rules j).1 ha he).2.2.1]; exact ht,hn⟩

theorem from_output {a : s.A} (hi : Exposed F W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hm : a.1.1 ∈ M) (hz : a.1.1 ∈ (f i).zone) (hw : a.1.2 ∈ W) :
    s.outs a 0 = s.outs a i.castSucc := by
  apply travel (s.outs a) _ _ (Fin.zero_le _)
  intro j _ hj
  apply s.step_out hm
  intro hu hv
  obtain ⟨ha,he,hn⟩ := hi.ignore_cut sys (show j < i from hj) hz hu hw hv
  exact ⟨((s.rules j).1 ha he).2.2.2,hn⟩

end Relaxed

end ATSP.Deletion
