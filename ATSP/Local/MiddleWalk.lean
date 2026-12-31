/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.FirstGate
public import ATSP.Certificate.Tour.LowParts

/-! # Choosing the walk and both gate codes on the original block

The fixed walk and both named optimizing halves are chosen before the
random scale. The table certificate is separated from the scale law.
Any realization paying at most the two gate charges inherits the
coverage estimate in the original price units.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Prices Deletion Rank ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {T B S : Finset V} {x φ : Amount V}
    {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V} {L : ℚ}
    {s : Scales.Row} {F : Finset ℚ}

def GenericData.succeeds (m : GenericData x φ Y S T L s) (H : Candidate x T) (x₀ y₀ : T) (r : Table.ArmChoice) (k : Table.Code) : Prop :=
  let p := load s (incoming φ T) (outgoing φ T)
  H.Good (localPrice Y S T L) (fun i j => m.model.entry p i j x₀ y₀ r k) p

theorem Data.choose (m : Data x φ Y S T L s) (hex : Table.Excluded s) :
    ∃ C : Finset (Candidate x T), C.card ≤ budget (Fintype.card V) T.card ∧
      ∃ H ∈ C, ∃ x₀ y₀ r k, m.succeeds H x₀ y₀ r k := by
  obtain ⟨C,hC,H,hH,good⟩ := Table.middle_walk m.input m.output m.localInstance
    (m.model.envelope_dominates _) hex m.member m.positive m.level
  obtain ⟨x₀,y₀,r,k,eq⟩ := m.model.envelope_attained (load s (incoming φ T) (outgoing φ T))
    H.start H.stop
  refine ⟨C,hC,H,hH,x₀,y₀,r,k,?_⟩
  rw [Candidate.Good,eq] at good
  exact good

theorem GenericData.bound (m : GenericData x φ Y S T L s)
    (D : Scale.Distribution (Scale.cuts F) Scales.rows)
    (hd : 0 < incoming φ T) (he : incoming φ T ≤ outgoing φ T) (hhalf : outgoing φ T < 1/2)
    (cut : 1/outgoing φ T ∈ F) (hr : Scale.rowFor (1/outgoing φ T) 2 Scales.rows = some s)
    (ht : Block x Y S T) (h : System 0 (arcCost c) x Y π) (hl : 0 < L)
    {H : Candidate x T} {x₀ y₀ : T} {r : Table.ArmChoice} {k : Table.Code}
    (good : m.succeeds H x₀ y₀ r k)
    (f : Scale.Charge)
    (pointwise : m.model.GateEstimate (incoming φ T) (outgoing φ T)
      (fare (localPrice Y S T L) H.start H.trail) H.start H.stop x₀ y₀ r k
      (fun σ o => f σ o / (L:ℝ))) :
    Scale.expectation D.law f ≤ Scale.allowance *
      (coverage (residual Y S) H.start H.trail : ℝ) := by
  have hi := m.model.value_box x₀ y₀ H.start
  have hj := m.model.value_box x₀ y₀ H.stop
  unfold GenericData.succeeds at good
  dsimp only at good
  refine first_gate_bound D hd he hhalf cut hr ht h H hl good ?_ ?_ ?_ ?_
    (Table.entry_cast _ _ _ r k _).le f ?_
  · exact Rat.cast_nonneg.mpr (add_nonneg (hi 8).1 (hj 9).1)
  · exact_mod_cast m.model.x_le x₀ y₀ H.start H.stop k
  · exact Rat.cast_nonneg.mpr (Table.yAt_nonneg hi hj _)
  · exact Rat.cast_nonneg.mpr (Table.zAt_nonneg hi hj _)
  · intro σ h₂ h₃
    have le := pointwise σ h₂ h₃
    rw [← add_div,div_le_iff₀ (show 0 < (L:ℝ) by exact_mod_cast hl),mul_comm] at le
    exact le

end ATSP.Local
