/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Credit
public import ATSP.Reduction.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Selecting a nonempty family of simultaneous cuts -/

@[expose] public section
namespace ATSP.Reduction

variable {L : Finset ℕ} {u : ℕ → ℕ} {A b : ℕ}

theorem dyadic (hm : 0 < L.card) (hu : ∀ i ∈ L, 0 < u i) (hp : 0 < A*b)
    (hl : L.card ≤ 2*(L.filter (fun i => u i ≤ A*b)).card) :
    ∃ j K, j ≤ A*b ∧ K ⊆ L ∧ K.Nonempty ∧ L.card ≤ 2*buckets A b*K.card ∧
      ∀ i ∈ K, j ≤ u i ∧ u i < 2*j := by
  let S := L.filter (fun i => u i ≤ A*b)
  let P := Finset.range (buckets A b)
  let C := fun k => S.filter (fun i => (u i).log2 = k)
  have he : P.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨k,hk,hc⟩ := Finset.exists_max_image P (fun z => (C z).card) he
  have hs : S ⊆ P.biUnion C := by
    intro i hi
    have hh := Finset.mem_filter.mp hi
    have hlog := (Nat.log2_self_le (hu i hh.1).ne').trans hh.2
    exact Finset.mem_biUnion.mpr ⟨(u i).log2,Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr ((Nat.le_log2 hp.ne').mpr hlog)),Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have ht := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hh := ht.trans (Finset.sum_le_card_nsmul P (fun z => (C z).card) (C k).card hc)
  unfold P at hh
  rw [Finset.card_range,smul_eq_mul] at hh
  have hlen : L.card ≤ 2*buckets A b*(C k).card := by
    rw [mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left 2 hh)
  have hn : (C k).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hlen
    exact hm.not_ge hlen
  refine ⟨2^k,C k,(Nat.le_log2 hp.ne').mp
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),hn,hlen,?_⟩
  intro i hi
  obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hi
  rw [← hk]
  exact ⟨Nat.log2_self_le (hu i (Finset.mem_filter.mp hs).1).ne',
    by rw [← pow_succ']; exact Nat.lt_log2_self⟩

theorem cheap_levels (hh : 4*L.sum u < A*b*L.card) :
    L.card ≤ 2*(L.filter (fun i => u i ≤ A*b)).card := by
  let E := L.filter (fun i => ¬u i ≤ A*b)
  have he : E.card*(A*b) ≤ L.sum u := by
    have hh : E.sum (fun _ => A*b) ≤ E.sum u :=
      Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
    rw [Finset.sum_const,smul_eq_mul] at hh
    exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _))
  have hl : 4*E.card < L.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := A*b)
    rw [mul_assoc,mul_comm L.card]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ he) hh
  have hm := Finset.card_filter_add_card_filter_not (s := L) (fun i => u i ≤ A*b)
  unfold E at hl
  omega

end ATSP.Reduction
