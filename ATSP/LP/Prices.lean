/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.RootFlows
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! # One pricing LP for tours and paths (Section 2 and Appendix G)

The set B excludes a root for tours, or both terminals for paths. Use outgoing
minus incoming divergence b, so our potential is the negative of the paper's.
Each cut row has its own nonnegative surplus. This makes the complementary
slackness equations identical for both problems. -/

@[expose] public section
namespace ATSP.Prices
open Matrix Finset

variable {V : Type*} [DecidableEq V]

abbrev Shore (B : Finset V) := {S : Finset V // S.Nonempty ∧ Disjoint S B}

def enters (S : Finset V) (e : V × V) : ℚ :=
  if e.2 ∈ S ∧ e.1 ∉ S then 1 else 0

def incidence (e : V × V) (v : V) : ℚ :=
  (if v = e.1 then 1 else 0) - (if v = e.2 then 1 else 0)

variable [Fintype V] {B : Finset V}

def charge (Y : Shore B → ℚ) (π : V → ℚ) (e : V × V) : ℚ :=
  (∑ S, Y S * enters S.val e) + (π e.1 - π e.2)

def value (b : V → ℚ) (Y : Shore B → ℚ) (π : V → ℚ) : ℚ :=
  (∑ S, Y S) + ∑ v, b v * π v

structure Feasible (B : Finset V) (b : V → ℚ) (x : Amount V) : Prop where
  nonneg : 0 ≤ x
  balance : ∀ i, div x i = b i
  cut : ∀ S : Shore B, 1 ≤ incoming x S.val

theorem incoming_eq (x : Amount V) (S : Finset V) :
    (∑ e, x e * enters S e) = incoming x S := by
  rw [Fintype.sum_prod_type, sum_comm]
  unfold incoming
  rw [← sum_filter_of_ne (s := univ) (p := fun j => j ∈ S) (f := fun j =>
    ∑ i, x (i,j) * enters S (i,j)) (by
      intro j _ hj
      by_contra hn
      simp [enters, hn] at hj)]
  simp only [filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun j hj => ?_
  rw [show univ \ S = univ.filter (fun i => i ∉ S) by ext; simp, sum_filter]
  simp [enters, hj]

theorem div_eq (x : Amount V) (v : V) :
    (∑ e, x e * incidence e v) = div x v := by
  simp only [incidence, Fintype.sum_prod_type, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [div]
  rw [sum_comm]
  simp

abbrev Row (B : Finset V) := (V × V) ⊕ Shore B
abbrev Col (B : Finset V) := Shore B ⊕ V

def constraints (B : Finset V) : Matrix (Row B) (Col B) ℚ :=
  Matrix.of <| Sum.elim
    (fun e => Sum.elim (fun S => enters S.val e) (incidence e))
    (fun S => Sum.elim (fun T => if S = T then -1 else 0) (fun _ => 0))

def rhs (B : Finset V) (c : Amount V) : Row B → ℚ := Sum.elim c 0
def objective (B : Finset V) (b : V → ℚ) : Col B → ℚ := Sum.elim (fun _ => 1) b

theorem eval_arc (z : Col B → ℚ) (e : V × V) :
    (constraints B *ᵥ z) (.inl e) = charge (z ∘ Sum.inl) (z ∘ Sum.inr) e := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, constraints, of_apply,
    Sum.elim_inl, Sum.elim_inr, charge, Function.comp_apply, incidence, sub_mul, sum_sub_distrib]
  simp [mul_comm]

theorem eval_shore (z : Col B → ℚ) (S : Shore B) :
    (constraints B *ᵥ z) (.inr S) = -z (.inl S) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, constraints]

theorem eval_value (b : V → ℚ) (z : Col B → ℚ) :
    objective B b ⬝ᵥ z = value b (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  simp [objective, dotProduct, Fintype.sum_sum_type, value]

theorem eval_cost (c : Amount V) (y : Row B → ℚ) :
    y ⬝ᵥ rhs B c = c ⬝ᵥ (y ∘ Sum.inl) := by
  simp [rhs, dotProduct, Fintype.sum_sum_type, mul_comm]

theorem eval_in (y : Row B → ℚ) (S : Shore B) :
    (y ᵥ* constraints B) (.inl S) = incoming (y ∘ Sum.inl) S.val - y (.inr S) := by
  rw [← incoming_eq]
  simp [vecMul, dotProduct, Fintype.sum_sum_type, constraints, sub_eq_add_neg]

theorem eval_div (y : Row B → ℚ) (i : V) :
    (y ᵥ* constraints B) (.inr i) = div (y ∘ Sum.inl) i := by
  rw [← div_eq]
  simp [vecMul, dotProduct, Fintype.sum_sum_type, constraints]

def surplus (B : Finset V) (x : Amount V) : Row B → ℚ :=
  Sum.elim x (fun S => incoming x S.val - 1)

theorem Feasible.surplus_spec {b : V → ℚ} {x : Amount V} (hx : Feasible B b x) :
    0 ≤ surplus B x ∧ surplus B x ᵥ* constraints B = objective B b := by
  constructor
  · rintro (e|S)
    · exact hx.nonneg e
    · exact sub_nonneg.mpr (hx.cut S)
  · funext i
    cases i with
    | inl S =>
      rw [eval_in]
      change incoming x S.val - (incoming x S.val - 1) = 1
      exact sub_sub_cancel _ _
    | inr i => rw [eval_div]; exact hx.balance i


variable {b : V → ℚ} {c x : Amount V}

structure Optimal (B : Finset V) (b : V → ℚ) (c x : Amount V) : Prop
    extends Feasible B b x where
  minimal : ∀ u, Feasible B b u → c ⬝ᵥ x ≤ c ⬝ᵥ u

/-- Dual feasibility only on the support. This permits shrinking a shore. -/
structure Supports (b : V → ℚ) (c x : Amount V) (z : Col B → ℚ) : Prop where
  nonneg : ∀ S, 0 ≤ z (.inl S)
  bound : ∀ e, 0 < x e → charge (z ∘ Sum.inl) (z ∘ Sum.inr) e ≤ c e
  covers : c ⬝ᵥ x ≤ objective B b ⬝ᵥ z

theorem exists_optimal (hc : 0 ≤ c) (h : ∃ u, Feasible B b u) :
    ∃ x, Optimal B b c x ∧ ∃ z : Col B → ℚ, Supports b c x z := by
  obtain ⟨u, hu⟩ := h
  have hn : 0 ≤ rhs B c := by
    rintro (e|S)
    · exact hc e
    · exact le_rfl
  obtain ⟨z, y, hz, hy, he, heq⟩ :=
    Matrix.exists_dual_eq_of_bddAbove (constraints B) (rhs B c) (objective B b)
      ⟨0, by rwa [mulVec_zero]⟩
      ⟨surplus B u ⬝ᵥ rhs B c, Set.forall_mem_image.mpr fun _ h' =>
        dotProduct_le_dotProduct_of_mulVec_le h' hu.surplus_spec.1 hu.surplus_spec.2⟩
  rw [eval_cost] at heq
  refine ⟨y ∘ Sum.inl, ⟨⟨fun e => hy (.inl e), ?_, ?_⟩, ?_⟩, z, ?_, ?_, heq.le⟩
  · intro i
    rw [← eval_div, he]
    rfl
  · intro S
    have hh := congrFun he (.inl S)
    rw [eval_in] at hh
    change incoming _ _ - _ = 1 at hh
    have hp : 0 ≤ y (.inr S) := hy _
    linarith
  · intro w hw
    have h' := dotProduct_le_dotProduct_of_mulVec_le hz hw.surplus_spec.1 hw.surplus_spec.2
    rw [eval_cost, ← heq] at h'
    exact h'
  · intro S
    have hs := hz (.inr S)
    rw [eval_shore] at hs
    exact neg_nonpos.mp hs
  · intro e _
    rw [← eval_arc]
    exact hz (.inl e)

theorem Supports.exact {z : Col B → ℚ} (hz : Supports b c x z) (hx : Feasible B b x) :
    objective B b ⬝ᵥ z = c ⬝ᵥ x ∧
    (∀ S, 0 < z (.inl S) → incoming x S.val = 1) ∧
    ∀ e, 0 < x e → charge (z ∘ Sum.inl) (z ∘ Sum.inr) e = c e := by
  let y := surplus B x
  let slack (i : Row B) := y i * (rhs B c i - (constraints B *ᵥ z) i)
  have hn (i) : 0 ≤ slack i := by
    rcases (hx.surplus_spec.1 i).eq_or_lt with h|h
    · simp [slack, y, show surplus B x i = 0 from h.symm]
    apply mul_nonneg h.le
    apply sub_nonneg.mpr
    cases i with
    | inl e => rw [eval_arc]; exact hz.bound e h
    | inr S => rw [eval_shore]; exact neg_nonpos.mpr (hz.nonneg S)
  have hs : ∑ i, slack i = c ⬝ᵥ x - objective B b ⬝ᵥ z := by
    change y ⬝ᵥ (rhs B c - constraints B *ᵥ z) = _
    rw [dotProduct_sub, eval_cost, dotProduct_mulVec, show y ᵥ* constraints B = _ from
      hx.surplus_spec.2]
    rfl
  have hz' := le_antisymm (hs.trans_le (sub_nonpos.mpr hz.covers)) (sum_nonneg fun i _ => hn i)
  have he (i) : slack i = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp hz' i (mem_univ i)
  refine ⟨(sub_eq_zero.mp (hs.symm.trans hz')).symm, fun S hS => ?_, fun e h => ?_⟩
  · have hh := he (.inr S)
    unfold slack at hh
    rw [eval_shore] at hh
    change (incoming x S.val - 1) * (0 - -z (.inl S)) = 0 at hh
    rw [sub_neg_eq_add, zero_add] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hS.ne')
  · have hh := he (.inl e)
    unfold slack at hh
    rw [eval_arc] at hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h.ne')).symm

end ATSP.Prices
