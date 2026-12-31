/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlatInput

/-! # Flat tables for the anchored and parameterized inputs

The tour input already stores its anchor twice. For an instance with a
supplied accuracy parameter, keep that rational alongside the table.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Flat
open Turing.MultiTapeTM ComputableInPolyTime

theorem flat_tour_time :
    ComputableInPolyTime (fun z => flat z.2.2 z.2.1 z.2.1) MetricTape.encTour instanceEnc := by
  have h : ComputableInPolyTime (fun z => ⟨z.1,(z.2.1,z.2.1),z.2.2⟩)
      MetricTape.encTour MetricTape.encInstance := of_eq fun _ => rfl
  exact flat_time.comp h

theorem flat_path_time :
    ComputableInPolyTime (fun z => (z.1,flat z.2.2.2 z.2.2.1.1 z.2.2.1.2))
      MetricTape.encPath (encProd encRat instanceEnc) :=
  (fst encRat MetricTape.encInstance).prod
    (flat_time.comp (snd encRat MetricTape.encInstance))

theorem input_equal_time :
    ComputableInPolyTime (fun z => decide (z.2.1.1 = z.2.1.2))
      MetricTape.encInstance encBool := by
  apply (equal_time.comp flat_time).of_enc_eq
  intro z
  by_cases h : z.2.1.1 = z.2.1.2
  · simp [Function.comp_apply,h,equal_flat]
  · have no : equal (flat z.2.2 z.2.1.1 z.2.1.2) = false :=
      Bool.eq_false_iff.mpr (fun he => h ((equal_flat _ _ _).mp he))
    simp [Function.comp_apply,h,no]

theorem flat_length {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n) :
    (instanceEnc (flat c s t)).length =
      2 * (2*n + 1 + (2*s.val + 1 + t.val)) + 1 +
      (encList encRat (MetricTape.entries c)).length := by
  simp only [instanceEnc,flat,Cslib.Encoding.length_encProd,encUnary_apply,List.length_replicate]

theorem flat_bound {n : ℕ} (c : DirectedMetric (Fin n)) (s t : Fin n) :
    (instanceEnc (flat c s t)).length ≤ 3 * (MetricTape.input c s t).length := by
  have hn : n ≤ n*n := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt s.isLt)
  have size := MetricTape.square_le c
  have block := MetricTape.block_le c
  have he := MetricTape.metric_le_input c s t
  rw [flat_length]
  omega

end ATSP.Runtime.Flat
