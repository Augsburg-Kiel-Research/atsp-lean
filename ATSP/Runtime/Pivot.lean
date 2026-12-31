/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.SeedLP
public import ATSP.Local.Supply
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Computing the two pivot supplies with one LP

The first supply has unit demand at the pivot, zero net flow at
all other vertices of the block, and unrestricted divergence outside.
The second supply is obtained by reversing the unused capacities.
-/

set_option synthInstance.maxSize 1024
@[expose] public section
namespace ATSP.Runtime.Pivot
open Finset Matrix Rank Local Optimize
open ATSP.Runtime.Compact (Bits)
open SeedLP (Row)

variable {V : Type} [Fintype V] [DecidableEq V] {T : Finset V}
    {x f : Amount V} {v : V} {k : ℕ}

def matrix (T : Finset V) : Matrix (Row V) (V × V) ℚ :=
  Matrix.of <| Sum.elim (fun e => Pi.single e 1) <|
    Sum.elim (fun e => Pi.single e (-1)) <|
      Sum.elim (fun i a => if i ∈ T then Prices.incidence a i else 0)
        (fun i a => if i ∈ T then -Prices.incidence a i else 0)

def rhs (x : Amount V) (v : V) : Row V → ℚ :=
  Sum.elim x (Sum.elim 0 (Sum.elim (fun i => if i = v then -1 else 0)
    (fun i => if i = v then 1 else 0)))

omit [Fintype V] in
theorem matrix_bits (i : Row V) (e : V × V) : Bits (matrix T i e) 0 := by
  apply Bits.unit
  rcases i with i|i|i|i <;> simp only [matrix,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.single_apply, Prices.incidence] <;> split_ifs <;> simp

omit [Fintype V] in
theorem rhs_bits (v : V) (h : ∀ e, Bits (x e) k) (i : Row V) : Bits (rhs x v i) k := by
  rcases i with e|e|i|i
  · exact h e
  · exact Bits.zero _
  · exact Bits.ite ((Bits.one.mono (Nat.zero_le k)).neg) (Bits.zero _)
  · exact Bits.ite (Bits.one.mono (Nat.zero_le k)) (Bits.zero _)

theorem feasible (hv : v ∈ T) : matrix T *ᵥ f ≤ rhs x v ↔ Supply x f T v := by
  have pos (i : V) : (fun a => if i ∈ T then Prices.incidence a i else 0) ⬝ᵥ f =
      if i ∈ T then div f i else 0 := by
    by_cases h : i ∈ T
    · simp only [h,ite_true]
      rw [dotProduct_comm]
      exact Prices.div_eq f i
    · simp [h,dotProduct]
  have neg (i : V) : (fun a => if i ∈ T then -Prices.incidence a i else 0) ⬝ᵥ f =
      if i ∈ T then -div f i else 0 := by
    by_cases h : i ∈ T
    · simp only [h,ite_true]
      change -(fun e => Prices.incidence e i) ⬝ᵥ f = _
      rw [neg_dotProduct,dotProduct_comm]
      exact congrArg Neg.neg (Prices.div_eq f i)
    · simp [h,dotProduct]
  simp only [Pi.le_def,Sum.forall,mulVec,matrix,rhs,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    single_dotProduct,one_mul,neg_one_mul,Pi.zero_apply,pos,neg,neg_nonpos]
  constructor
  · rintro ⟨le,nn,hi,lo⟩
    refine ⟨⟨nn,fun i h => ?_⟩,le⟩
    have hu := hi i
    have hl := lo i
    rw [ite_eq_left h] at hu hl
    split_ifs at hu hl ⊢ <;> linarith
  · intro h
    refine ⟨h.le,h.nn,fun i => ?_,fun i => ?_⟩ <;> by_cases hi : i ∈ T
    · rw [ite_eq_left hi,h.net i hi]
    · simp [hi,show i ≠ v from fun h => hi (h.symm ▸ hv)]
    · rw [ite_eq_left hi,h.net i hi]
      split <;> simp
    · simp [hi,show i ≠ v from fun h => hi (h.symm ▸ hv)]

variable [BoxLP.Order V]

def run (solver : Solver) (x : Amount V) (T : Finset V) (v : V) :=
  solver _ _ (matrix T) (rhs x v) (width x)

theorem supplies {solver : Solver} (correct : Correct solver) (hx : TourFeasible x)
    (ht : T ≠ univ) (hv : v ∈ T) :
    ∃ f, run solver x T v = some f ∧ Supply x f T v ∧ Supply (rev x) (rev (x-f)) T v ∧
      ∀ R ⊆ T, v ∉ R → incoming f R + incoming (rev (x-f)) R = incoming x R := by
  obtain ⟨q,_,hq,_⟩ := supply_pair hx ht hv
  obtain ⟨f,he,hf⟩ := solve_of_feasible correct
    (fun i e => (matrix_bits (T := T) i e).mono (Nat.zero_le _)) (rhs_bits v (width_bits x))
    ⟨q,(feasible hv).mpr hq⟩
  have h := (feasible hv).mp hf
  have net (i) : div (rev (x-f)) i = div f i := by
    have hh := hx.balance i
    simp only [div,rev,Pi.sub_apply,sum_sub_distrib] at hh ⊢
    linarith
  refine ⟨f,he,h,⟨⟨fun _ => sub_nonneg.mpr (h.le _),fun i hi =>
    (net i).trans (h.net i hi)⟩,fun _ => sub_le_self _ (h.nn _)⟩,?_⟩
  intro R sub hn
  have hc : incoming (rev (x-f)) R = incoming (x-f) R := by
    change outgoing (x-f) R = incoming (x-f) R
    apply sub_eq_zero.mp
    rw [← sum_div]
    refine sum_eq_zero fun i hi => ?_
    have hf' := h.net i (sub hi)
    rw [ite_eq_right (show i ≠ v from fun e => hn (e ▸ hi))] at hf'
    have hh := hx.balance i
    simp only [div,Pi.sub_apply,sum_sub_distrib] at hf' hh ⊢
    linarith
  rw [hc]
  simp only [incoming,Pi.sub_apply,sum_sub_distrib,add_sub_cancel]

end ATSP.Runtime.Pivot
