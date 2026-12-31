/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Flux
public import ATSP.Scaled.Ends
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Marked entry and exit across a block boundary -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled.Observation
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S M : Finset V} {Y : Prices.Shore B → ℚ}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512
variable (s : Observation F D M)


theorem intact {a : D.Label} (hu : a.1.1 ∈ (f i).zone) (hv : a.1.2 ∈ (f i).zone)
    {k : Fin (n+1)} (hk : k ≤ i.castSucc) :
    s.ins a k = s.ins a 0 ∧ s.outs a k = s.outs a 0 := by
  induction k using Fin.induction with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have hh := nested F (i := j) (j := i) (show j < i from hk).le hu hv
    have hn (b : Bool) : D.chooseGate j b a = none := by
      cases ha : D.chooseGate j b a with
      | none => rfl
      | some p =>
        have hm := Ledger.hits ha
        cases b
        · exact False.elim (hm.2 (hh.mp hm.1))
        · exact False.elim (hm.2 (hh.mpr hm.1))
    rw [← s.input_bypass a j (by rw [D.head_eq,hn]; rfl),
      ← s.output_bypass a j (by rw [D.tail_eq,hn]; rfl)]
    exact ih (Fin.castSucc_lt_succ.le.trans hk)

theorem internal_equal {a : D.Label} (hu : a.1.1 ∈ (f i).zone) (hv : a.1.2 ∈ (f i).zone) :
    (if a.1.1 ∈ M then s.outs a i.castSucc else 0) =
    (if a.1.2 ∈ M then s.ins a i.castSucc else 0) := by
  obtain ⟨h₁,h₂⟩ := s.intact hu hv le_rfl
  have ha := (F.owner i).2.1 hu
  have hb := (F.owner i).2.1 hv
  rw [h₁,h₂,← s.mid ha hb]
  by_cases hz : s.ins a 0 = 0
  · simp [hz]
  · simp only [s.color a hz i ha hb]

def exitMark (i : Fin n) (a : D.Label) :=
  if a.1.1 ∈ (f i).zone ∩ M ∧ a.1.2 ∉ (f i).zone then s.outs a i.castSucc else 0

def entryMark (i : Fin n) (a : D.Label) :=
  if a.1.2 ∈ (f i).zone ∩ M ∧ a.1.1 ∉ (f i).zone then s.ins a i.castSucc else 0

theorem cross_diff (i : Fin n) (a : D.Label) :
    s.exitMark i a - s.entryMark i a =
    (if a.1.1 ∈ (f i).zone ∩ M then s.outs a i.castSucc else 0) -
    (if a.1.2 ∈ (f i).zone ∩ M then s.ins a i.castSucc else 0) := by
  by_cases hu : a.1.1 ∈ (f i).zone
  · by_cases hv : a.1.2 ∈ (f i).zone
    · simp [exitMark,entryMark,hu,hv,s.internal_equal hu hv]
    · simp [exitMark,entryMark,hu,hv]
  · simp [exitMark,entryMark,hu]

theorem cross_flux (i : Fin n) : ∑ a, s.exitMark i a = ∑ a, s.entryMark i a := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp only [s.cross_diff,sum_sub_distrib]
  exact sub_eq_zero.mpr (s.flux i)

theorem no_output (i : Fin n)
    (h : ∀ a : D.Label, a.1.2 ∈ (f i).zone ∩ M → a.1.1 ∉ (f i).zone → s.ins a i.castSucc = 0)
    (a : D.Label) (hu : a.1.1 ∈ (f i).zone ∩ M) (hv : a.1.2 ∉ (f i).zone) :
    s.outs a i.castSucc = 0 := by
  have hn (b : D.Label) : 0 ≤ s.exitMark i b := by
    unfold exitMark
    split
    · exact (s.nonneg _).1
    · exact le_rfl
  have hz : ∑ b, s.exitMark i b = 0 := by
    rw [s.cross_flux]
    apply sum_eq_zero
    intro b _
    unfold entryMark
    split
    · rename_i hb
      exact h b hb.1 hb.2
    · rfl
  have ha := (sum_eq_zero_iff_of_nonneg (fun b _ => hn b)).mp hz a (mem_univ _)
  rw [exitMark,ite_eq_left (And.intro hu hv)] at ha
  exact ha

theorem crossing_input (i : Fin n) (a : D.Label) (hu : a.1.1 ∈ (f i).zone ∩ M)
    (hv : a.1.2 ∉ (f i).zone) (ha : s.outs a i.castSucc ≠ 0) :
    ∃ b : D.Label, b.1.2 ∈ (f i).zone ∩ M ∧ b.1.1 ∉ (f i).zone ∧ s.ins b i.castSucc ≠ 0 := by
  by_contra! h
  exact ha (s.no_output i h a hu hv)

end ATSP.Scaled.Observation
