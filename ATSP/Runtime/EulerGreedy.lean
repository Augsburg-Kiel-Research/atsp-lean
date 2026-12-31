/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.EulerAccess

/-! # Exact binary evaluation of a capacity-weighted threshold with ties -/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
@[expose] public section
namespace ATSP.Runtime.Decision.Greedy
open ATSP.Machine Finset Pricing

variable {Ω : Type} {R A : Type} [Code R] [Code A]
    {I : Ω → Type} {e : Ω → R} {a : ∀ t, I t ↪ A}
    {f c : ∀ t, I t → ℚ} {m r : Ω → ℚ}

theorem above_time (hc : Readable e a c) (hf : Readable e a f) (hr : Runs e r) :
    Readable e a (fun t => above (c t) (f t) (r t)) := by
  constructor
  intro Γ D inst z p i hz hi
  exact ((hr.base hz).lt (hf.run p i hz hi)).branch (hc.run p i hz hi) (.const 0)

theorem tied_time (hc : Readable e a c) (hf : Readable e a f) (hr : Runs e r) :
    Readable e a (fun t => tied (c t) (f t) (r t)) := by
  constructor
  intro Γ D inst z p i hz hi
  exact ((hr.base hz).equal (hf.run p i hz hi)).branch (hc.run p i hz hi) (.const 0)

private theorem maximum (s : Finset ℚ) :
    (((ordered number s).argmax id).map number).getD 0 = if h : s.Nonempty then s.max' h else 0 := by
  by_cases h : s.Nonempty
  · rw [dite_eq_left h]
    cases he : (ordered number s).argmax id with
    | none =>
      obtain ⟨i,hi⟩ := h
      have hh := (mem_ordered number s i).mpr hi
      rw [List.argmax_eq_none.mp he] at hh
      contradiction
    | some j =>
      have hj : j ∈ (ordered number s).argmax id := he
      refine le_antisymm (le_max' _ _ ((mem_ordered number _ _).mp (List.argmax_mem hj))) ?_
      change s.max' h ≤ j
      apply max'_le
      intro i hi
      exact List.le_of_mem_argmax ((mem_ordered number _ i).mpr hi) hj
  rw [dite_eq_right h,not_nonempty_iff_eq_empty.mp h]
  rw [show ordered number ∅ = [] from List.eq_nil_of_length_eq_zero (by simp)]
  rfl

variable [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]

theorem threshold_time (hu : HasSet e a (fun _ => univ)) (hc : Readable e a c)
    (hf : Readable e a f) (hm : Runs e m) :
    Runs e (fun t => threshold (c t) (f t) (m t)) := by
  let ys := fun u => univ.image (f u)
  have values : HasSet e (fun _ => number) ys := hu.image f (hf.each _)
  have candidates : HasSet e (fun _ => number) (fun u => thresholds (c u) (f u) (m u)) := by
    refine values.filter (fun u r => (∑ i, above (c u) (f u) r i) ≤ m u ∧
      m u ≤ (∑ i, above (c u) (f u) r i) + ∑ i, tied (c u) (f u) r i) ?_
    let z := setRead ys e (fun _ => number)
    have base : Runs z (fun t => e t.w) := (Runs.input _).fst
    have hh : Runs z (fun t => t.item) := HasSet.item
    have univ' : HasSet z (fun t => a t.w) (fun _ => univ) := hu.capture
    have up := (above_time (hc.base base) (hf.base base) hh).sum univ'
    have tie := (tied_time (hc.base base) (hf.base base) hh).sum univ'
    exact (up.le hm.capture).conj (hm.capture.le (up.add tie))
  exact ((candidates.scan.maxRecord (fun _ => id) (Runs.item _ _ _)).getD (.const 0)).congr
    (fun _ => maximum _)

theorem select_time (hu : HasSet e a (fun _ => univ)) (hc : Readable e a c)
    (hf : Readable e a f) (hm : Runs e m) :
    Readable e a (fun t => select (c t) (f t) (m t)) := by
  have v := threshold_time hu hc hf hm
  have up := above_time hc hf v
  have tie := tied_time hc hf v
  have frac := (hm.sub (up.sum hu)).div (tie.sum hu)
  constructor
  intro Γ D inst z p i hz hi
  exact (up.run p i hz hi).add ((frac.base hz).mul (tie.run p i hz hi))

end ATSP.Runtime.Decision.Greedy
