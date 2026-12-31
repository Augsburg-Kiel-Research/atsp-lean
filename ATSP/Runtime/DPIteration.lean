/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPInitial

/-! # Binary polynomial time for the prescribed path with a restricted tour machine

We count the entire table computation in every round. The exponent in the
bound is allowed to depend on the fixed rational approximation parameters. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

open Turing.MultiTapeTM

variable {Ω : Type*} {R : Type} [Code R] {e : Ω → R} {n : Ω → ℕ}
    {c : ∀ x, DirectedMetric (Fin (n x))} {sub : Parts} {α ε : ℚ}

theorem rounds_time (hn : Runs e n) : Runs e (fun x => rounds (n x)) := by
  have h : Runs e (fun x => (encNat (n x)).length) :=
    hn.call ((ComputableInPolyTime.encoding_length encNat).comp
      ComputableInPolyTime.unary_to_binary)
  apply ((h.subN (.const 1)).plus (.const 2)).congr
  intro x
  rw [rounds,encNat_apply,Nat.size_eq_bits_len]
  by_cases hx : n x = 0
  · simp [hx]
  have lo : (n x).log2 < (n x).size := Nat.lt_size.mpr (Nat.log2_self_le hx)
  have hi : (n x).size ≤ (n x).log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  omega

theorem limit_time (hn : Runs e n) (A : ℕ) :
    Runs e (fun x => limited A (Fintype.card (Fin (n x))+2)) := by
  have h := hn.plus (.const 2)
  apply ((h.leN (.const (cap A))).branch h (.const (cap A))).congr
  intro x
  rw [limited_eq,Fintype.card_fin,min_def]

theorem limit_bound (m A : ℕ) : limited A (Fintype.card (Fin m)+2) ≤ cap A := by
  rw [limited_eq]
  exact min_le_right _ _

theorem valid (ha : 1 ≤ α) (he : 0 < ε) {m : ℕ} (d : DirectedMetric (Fin m))
    {solve : Solver (Fin m)} (ho : Subtour d α solve) (s t : Fin m) (k : ℕ) :
    Hamiltonian s t ((improve d (embed solve) α (delta α (tolerance ε)) s t)^[k]
      (initial d s t (List.finRange m))) := by
  induction k with
  | zero =>
    exact initial_hamiltonian d (fun i _ _ => List.mem_finRange i)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hh := tolerance_bounds he
    exact (lemma_ten (s := s) (t := t) ha (delta_bounds ha hh.1 hh.2.1).1
      (ho.oracle (zero_le_one.trans ha)) _ ih).1

theorem indexed_time (ht : Subtime sub) (hn : Runs e n)
    (hc : Runs e (fun x => MetricTape.entries (c x)))
    (ha : 1 ≤ α) (he : 0 < ε) (ho : ∀ x, Subtour (c x) α (sub (n x) (c x)))
    {s t : ∀ x, Fin (n x)}
    (hs : Runs e (fun x => (s x).val)) (hu : Runs e (fun x => (t x).val)) :
    Runs e (fun x => (indexedPath (c x) (sub (n x) (c x)) α ε (s x) (t x)).map Fin.val) := by
  let f := fun x => improve (c x) (embed (sub (n x) (c x))) α (delta α (tolerance ε)) (s x) (t x)
  let a := fun x r => (f x)^[r] (initial (c x) (s x) (t x) (List.finRange (n x)))
  let z := fun x r => (a x r).map Fin.val
  let A := parameter α (delta α (tolerance ε))
  let r := fun x => rounds (n x)
  have hb := limit_time hn A
  have size := hn.times (((Runs.const 2).times hn).plus (.const 1))
  have final : Runs e (fun x => z x (r x)) := by
    refine (rounds_time hn).iter z (initial_time hn hc hs hu) ?_ size.bound ?_
    · have hp : Runs (iterInput e r z) (fun u => (a u.w u.i).map Fin.val) := Runs.prev
      apply (step_time ht hn.outer hc.outer hb.outer
        (fun u => limit_bound (n u.w) A) hs.outer hu.outer hp).congr
      intro u
      unfold z a
      rw [Function.iterate_succ_apply']
      rfl
    · intro x i _
      have h := valid ha he (c x) (ho x) (s x) (t x) i
      exact vertices_bits _ (h.2.1.length_le_card.trans (Fintype.card_fin _).le)
  apply final.congr
  intro x
  simp only [indexedPath,algorithm,path,run,Fintype.card_fin]
  unfold z a r f
  rfl

end ATSP.Runtime.DP
