/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxSizeKernel
public import ATSP.Runtime.Hom.Solver
public import ATSP.Runtime.BoxTape
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

/-! # Output widths of the normalized system solver

The machine time certificate bounds the entire output word. A separate
explicit polynomial uses the unique restricted solution, providing a
common denominator as well as an entrywise binary bound.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.BoxLP
open Finset WTAP.Frontier WTAP.Time Turing.MultiTapeTM

theorem answer_time_size :
    ∃ c d : ℕ, ∀ D : Hom.Data,
      (encList encRat (Hom.answer D).2).length ≤ c * ((Hom.dataEnc D).length + 1)^d := by
  obtain ⟨c,d,h⟩ := Hom.answer_time.polyBounded_length.exists_le
  refine ⟨c,d,fun D => ?_⟩
  have hh := h D
  rw [length_encProd] at hh
  exact (Nat.le_add_left _ _).trans hh

variable {I J : Type} [Fintype I] [Fintype J] {k : ℕ}

omit [Fintype J] in
theorem cast_equations (M : I → J → ℤ) (q : I → ℚ) :
    Kernel.Equations M q ↔
      (∑ i, Schedule.System.cast q i) = 1 ∧
        ∀ j, ∑ i, (M i j:ℝ) * Schedule.System.cast q i = 0 := by
  unfold Kernel.Equations Schedule.System.cast
  constructor
  · intro h
    exact ⟨by exact_mod_cast h.1,fun j => by exact_mod_cast h.2 j⟩
  · intro h
    exact ⟨by exact_mod_cast h.1,fun j => by exact_mod_cast h.2 j⟩

def answerLength (m n k : ℕ) := Kernel.length (m+n) n k

theorem answer_size [Nonempty I] (cols : List I) (rows : List J) (M : I → J → ℤ)
    (hn : cols.Nodup) (hc : ∀ i, i ∈ cols) (hr : rows.Nodup) (hd : ∀ j, j ∈ rows)
    (hm : ∀ i j, |M i j| ≤ (2:ℤ)^k)
    (hs : (Hom.answer (Hom.encode cols rows M)).1 = true) :
    ∃ q, Hom.answer (Hom.encode cols rows M) = (true,cols.map q) ∧
      Hom.Normal M (Schedule.System.cast q) ∧
      Bound.Common q (answerLength (Fintype.card J) (Fintype.card I) k) := by
  classical
  have ht : Hom.test (Hom.encode cols rows M) = true := by
    unfold Hom.answer at hs
    split at hs
    · assumption
    · contradiction
  obtain ⟨R,hR,minimal,query⟩ := Hom.prune_spec cols rows M Hom.test_spec hn hc hr hd
    ((Hom.test_spec cols rows M hn hc hr hd).mp ht)
  obtain ⟨v,hv,hrv,uniq⟩ := Hom.recovery M R hR minimal
  obtain ⟨hr',hd'⟩ := Prune.colsRows_enum cols rows hn hc hr hd
  obtain ⟨q,hq,cast⟩ := Hom.linear_spec cols (Prune.colsRows rows cols)
    (Hom.restrict M R) hn hc hr' hd' v hrv uniq
  refine ⟨q,by rw [Hom.answer,ite_eq_left ht,query,hq],by rwa [cast],?_⟩
  have bound (i : I) (j : J ⊕ I) : |Hom.restrict M R i j| ≤ (2:ℤ)^k := by
    cases j with
    | inl j => exact hm i j
    | inr j =>
      have h : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
      simp only [Hom.restrict,Sum.elim_inr]
      split
      · simpa using h
      · simp
  have he : Kernel.Equations (Hom.restrict M R) q :=
    (cast_equations _ _).mpr (by rw [cast]; exact hrv.2)
  have unique (y : I → ℚ) (hy : Kernel.Equations (Hom.restrict M R) y) : y = q := by
    obtain ⟨total,zero⟩ := (cast_equations _ _).mp hy
    have eq := (uniq _ total zero).trans cast.symm
    funext i
    exact Rat.cast_injective (α := ℝ) (congrFun eq i)
  simpa only [answerLength,Fintype.card_sum] using Kernel.common bound he unique

end ATSP.Runtime.BoxLP
