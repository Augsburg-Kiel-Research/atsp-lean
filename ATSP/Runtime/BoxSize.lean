/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoxRunner
public import ATSP.Runtime.BoxSizeHom
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.GCongr

/-! # Explicit polynomial size of the actual LP solution

A successful run produces a rational vector with a small *shared*
denominator. Passing back through the positive homogeneous coordinate
replaces that denominator by the numerator of the coordinate. The
subtraction for a signed variable costs at most one extra bit.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime

variable {I J : Type} {k : ℕ}

namespace Bound

theorem Common.pullback {x : I → ℚ} (h : Common x k) (f : J → I) :
    Common (x ∘ f) k := by
  obtain ⟨d,v,hd,hu,hv,he⟩ := h
  exact ⟨d,v ∘ f,hd,hu,fun j => hv (f j),fun j => he (f j)⟩

theorem Common.mono {x : I → ℚ} {l : ℕ} (h : Common x k) (hle : k ≤ l) :
    Common x l := by
  obtain ⟨d,v,hd,hu,hv,he⟩ := h
  have hh : ((2^k:ℕ):ℤ) ≤ ((2^l:ℕ):ℤ) := Int.ofNat_le.mpr
    (Nat.pow_le_pow_right (by decide) hle)
  exact ⟨d,v,hd,hu.trans hh,fun j => (hv j).trans hh,he⟩

end Bound

namespace BoxLP
open ATSP.Runtime.Compact (Bits)
open WTAP.Frontier Turing.MultiTapeTM

theorem get_common {z : Col I J → ℚ} (hc : Bound.Common z k) (ht : 0 < t z) :
    Bound.Common (get z) (k+1) := by
  obtain ⟨d,v,hd,_,hv,he⟩ := hc
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  refine ⟨v (.inl ()),fun j => v (.inr (.inl j)) - v (.inr (.inr (.inl j))),?_,?_,?_,?_⟩
  · rw [t,he,lt_div_iff₀ hd',zero_mul] at ht
    exact_mod_cast ht
  · exact (le_abs_self _).trans ((hv _).trans
      (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))))
  · intro j
    dsimp only
    rw [pow_succ,mul_two,Nat.cast_add,sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (hv _) (by rw [abs_neg]; exact hv _))
  · intro j
    simp only [get,p,q,t,he,Int.cast_sub]
    rw [← sub_div,div_div_div_cancel_right₀ hd'.ne']

def outputLength (m n k : ℕ) :=
  answerLength (n+m) (1+(n+(n+m))) (width m n k) + 1

theorem outputLength_mono {m n h : ℕ} (hle : k ≤ h) :
    outputLength m n k ≤ outputLength m n h := by
  unfold outputLength answerLength Kernel.length width Bound.length Bound.integerLength
  dsimp only
  gcongr

variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    {A : Matrix I J ℚ} {b : I → ℚ} {x : J → ℚ}

/-- One machine polynomial controls the homogeneous answer for every
enumeration and every bounded rational instance, including failures. -/
theorem run_answer_size :
    ∃ c d : ℕ, ∀ {U W : Type} [DecidableEq U] [DecidableEq W] [Fintype U] [Fintype W]
      (r : Order U) (s : Order W) {M : Matrix U W ℚ} {w : U → ℚ} {h : ℕ},
      (∀ i j, Bits (M i j) h) → (∀ i, Bits (w i) h) →
      (encList encRat (Hom.answer (input (columns r s).items (rows r s).items M w h)).2).length
        ≤ c * (cost (Fintype.card U) (Fintype.card W) h + 1)^d := by
  obtain ⟨c,d,h⟩ := answer_time_size
  refine ⟨c,d,?_⟩
  intro U W _ _ _ _ r s M w l ha hb
  exact (h _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (run_size r s ha hb)) _))

theorem run_common (r : Order I) (s : Order J) (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) (hx : run r s A b k = some x) :
    Bound.Common x (outputLength (Fintype.card I) (Fintype.card J) k) := by
  simp only [run,solve] at hx
  split at hx
  next h =>
    obtain ⟨z,eq,normal,small⟩ := answer_size (columns r s).items (rows r s).items (data A b k)
      (columns r s).nodup (columns r s).full (rows r s).nodup (rows r s).full
      (data_bits ha hb) h
    simp only [input,eq,parse_map _ z (columns r s).full,Option.some.injEq] at hx
    subst x
    have hh := get_common small (positive (cast_iff.mp normal))
    simpa only [Col,Row,Fintype.card_sum,Fintype.card_unit,outputLength] using hh
  next => contradiction

theorem solver_common [Order I] [Order J] (E : Enumeration) (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) (hx : solver E I J A b k = some x) :
    Bound.Common x (outputLength (Fintype.card I) (Fintype.card J) k) :=
  run_common (E.order I) (E.order J) ha hb hx

def ratLength (k : ℕ) := 2*(k+1)+(k+1)+3

theorem rat_size {a : ℚ} (ha : Bits a k) : (encRat a).length ≤ ratLength k := by
  have hh : ((2:ℕ)^k).size ≤ k+1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  refine (length_encRat_le a ha.1 ha.2).trans ?_
  unfold ratLength
  gcongr

def vectorLength (n k : ℕ) := n * (2 * ratLength k + 1)

omit [DecidableEq J] in
theorem vector_size (s : Order J) (hx : Bound.Common x k) :
    (encList encRat (s.items.map x)).length ≤ vectorLength (Fintype.card J) k := by
  have hh := length_encList_le encRat (s.items.map x) (b := ratLength k) (by
    intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact rat_size (hx.bits j))
  rw [List.length_map] at hh
  exact hh.trans (Nat.mul_le_mul_right _ s.nodup.length_le_card)

theorem run_output_size (r : Order I) (s : Order J) (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) (hx : run r s A b k = some x) :
    (encList encRat (s.items.map x)).length ≤
      vectorLength (Fintype.card J) (outputLength (Fintype.card I) (Fintype.card J) k) :=
  vector_size s (run_common r s ha hb hx)

def maximumLength (m n k : ℕ) := outputLength (2*(m+n)+1) (m+n) k

theorem maximum_common [Order I] [Order J] (E : Enumeration) {c : J → ℚ} (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) (hc : ∀ j, Bits (c j) k)
    (hx : Optimize.maximum (solver E) A b c k = some x) :
    Bound.Common x (maximumLength (Fintype.card I) (Fintype.card J) k) := by
  unfold Optimize.maximum at hx
  obtain ⟨z,hs,rfl⟩ := Option.map_eq_some_iff.mp hx
  have h := solver_common E (Optimality.matrix_bits ha hb hc) (Optimality.rhs_bits hb hc) hs
  rw [(Optimality.size I J).1,(Optimality.size I J).2] at h
  exact h.pullback Sum.inl

theorem maximum_output_size [Order I] [Order J] (E : Enumeration) {c : J → ℚ} (ha : ∀ i j, Bits (A i j) k)
    (hb : ∀ i, Bits (b i) k) (hc : ∀ j, Bits (c j) k)
    (hx : Optimize.maximum (solver E) A b c k = some x) :
    (encList encRat ((E.order J).items.map x)).length ≤
      vectorLength (Fintype.card J) (maximumLength (Fintype.card I) (Fintype.card J) k) :=
  vector_size (E.order J) (maximum_common E ha hb hc hx)

end BoxLP
end ATSP.Runtime
