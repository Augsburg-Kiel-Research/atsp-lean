/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Incidence
public import ATSP.Scaled.Solo

/-! # Following a marked label to the central wire -/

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

variable (P : Policy F D H)
include P

theorem from_input {a : D.Label} (hi : Exposed F H W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (_hm : a.1.2 ∈ M) (hz : a.1.2 ∈ (f i).zone) (hw : a.1.1 ∈ W) :
    s.ins a 0 = s.ins a i.castSucc := by
  apply Relaxed.travel (s.ins a) _ _ (Fin.zero_le _)
  intro j _ hj
  apply s.input_bypass
  rw [D.head_eq]
  cases eq : D.chooseGate j true a with
  | none => rfl
  | some p =>
    obtain ⟨g,g'⟩ := p
    obtain ⟨hu,hv⟩ := Ledger.hits eq
    obtain ⟨ha,he,_⟩ := hi.ignore_cut sys (show j < i from hj) hz hu hw hv
    exact False.elim (Bool.noConfusion (single (P.high j ha he) eq).2.2.1)

theorem from_output {a : D.Label} (hi : Exposed F H W M i)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (hm : a.1.1 ∈ M) (hz : a.1.1 ∈ (f i).zone) (hw : a.1.2 ∈ W) :
    s.outs a 0 = s.outs a i.castSucc := by
  apply Relaxed.travel (s.outs a) _ _ (Fin.zero_le _)
  intro j _ hj
  cases eq : D.chooseGate j false a with
  | none => exact s.output_bypass a j (by rw [D.tail_eq,eq]; rfl)
  | some p =>
    obtain ⟨g,g'⟩ := p
    obtain ⟨ht,hn⟩ := Ledger.hits eq
    obtain ⟨ha,he,hu⟩ := hi.ignore_cut sys (show j < i from hj) hz ht hw hn
    have only := P.high j ha he
    obtain ⟨rfl,rfl,_⟩ := single only eq
    obtain ⟨hin,hout⟩ := Ledger.tail_action eq
    rw [← s.actual only] at hin hout
    by_cases zero : s.outs a j.castSucc = 0 ∧ s.outs a j.succ = 0
    · exact zero.1.trans zero.2.symm
    exfalso
    apply hu
    rcases not_and_or.mp zero with h|h
    · unfold outs at h
      rw [out_before] at h
      apply (s.marked_out hout h).mp
      rw [Ledger.left,D.line.site]
      change D.right _ ∈ M
      rwa [D.tail_site]
    · unfold outs at h
      rw [out_after,s.after_out] at h
      apply (s.marked_in hin h).mp
      rwa [D.tail_site]

end Observation

end ATSP.Scaled
