/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Rank
import ATSP.LP.Prices
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Quotient arcs and original labels in Lemma 1

Suppress loops in the quotient. A split found there can be disaggregated on
the actual original arcs, including when a pair of images has parallel ports.
-/

@[expose] public section
namespace ATSP.Rank
open Finset

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

def ends (p : U → V) (e : U × U) : V × V := (p e.1,p e.2)

def project (p : U → V) (x : Amount U) : Amount V :=
  fun a => if a.1 = a.2 then 0 else ∑ e with ends p e = a, x e

def pre (p : U → V) (S : Finset V) : Finset U := univ.filter (fun i => p i ∈ S)

omit [DecidableEq U] in
theorem sum_project (p : U → V) (x : Amount U) (w : Amount V) (hw : ∀ i, w (i,i) = 0) :
    ∑ a, project p x a * w a = ∑ e, x e * w (ends p e) := by
  have he (a : V × V) :
      project p x a * w a = ∑ e, if ends p e = a then x e * w a else 0 := by
    rcases a with ⟨i,j⟩
    by_cases h : i = j
    · simp [h, hw]
    · simp only [project, h, ite_false, sum_mul, sum_filter, ite_mul, zero_mul]
  simp only [he]
  rw [sum_comm]
  simp

theorem incoming_project (p : U → V) (x : Amount U) (S : Finset V) :
    incoming (project p x) S = incoming x (pre p S) := by
  rw [← Prices.incoming_eq, ← Prices.incoming_eq,
    sum_project _ _ _ (by intro i; simp [Prices.enters])]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : p e.2 ∈ S <;> simp [Prices.enters,ends,pre,h]

theorem outgoing_project (p : U → V) (x : Amount U) (S : Finset V) :
    outgoing (project p x) S = outgoing x (pre p S) := by
  have he : pre p (univ \ S) = univ \ pre p S := by ext i; simp [pre]
  conv => lhs; rw [← Finset.sdiff_sdiff_eq_self (subset_univ S)]
  rw [outgoing_compl, incoming_project, he,
    ← outgoing_compl, Finset.sdiff_sdiff_eq_self (subset_univ (pre p S))]

theorem project_feasible {x : Amount U} (hx : TourFeasible x) {p : U → V}
    (hp : Function.Surjective p) : TourFeasible (project p x) := by
  refine ⟨fun a => ?_, fun i => by simp [project], fun i => ?_, fun S hS hs => ?_⟩
  · unfold project
    split
    · exact le_rfl
    · exact sum_nonneg fun _ _ => hx.nonneg _
  · have h := sum_div (project p x) {i}
    rwa [sum_singleton, outgoing_project, incoming_project, cut_balance hx.balance, sub_self] at h
  · rw [incoming_project]
    refine hx.cut _ ?_ ?_
    · obtain ⟨i,hi⟩ := hS
      obtain ⟨u,rfl⟩ := hp i
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    · intro he
      apply hs
      refine Subset.antisymm (subset_univ _) ?_
      intro i _
      obtain ⟨u,rfl⟩ := hp i
      exact (mem_filter.mp (show u ∈ pre p S by rw [he]; exact mem_univ _)).2

/-- Proportional division within each fibre. The quotient has no loops,
so all arcs internal to a fibre get zero lower mass here. -/
def distribute (p : U → V) (x : Amount U) (φ : Amount V) : Amount U :=
  fun e => x e * (φ (ends p e) / project p x (ends p e))

omit [Fintype V] [DecidableEq U] in
theorem distribute_spec {p : U → V} {x : Amount U} {φ : Amount V}
    (hx : ∀ e, 0 ≤ x e) (hφ : ∀ a, 0 ≤ φ a) (hle : ∀ a, φ a ≤ project p x a) :
    project p (distribute p x φ) = φ ∧
    ∀ e, 0 ≤ distribute p x φ e ∧ distribute p x φ e ≤ x e := by
  have hu (a : V × V) : 0 ≤ project p x a := (hφ a).trans (hle a)
  constructor
  · funext a
    by_cases h : a.1 = a.2
    · have hzero : φ a = 0 :=
        le_antisymm (by simpa [project,h] using hle a) (hφ a)
      simp [project,h,hzero]
    · have eq : project p (distribute p x φ) a = project p x a * (φ a / project p x a) := by
        conv => lhs; rw [project, ite_eq_right h]
        conv => rhs; lhs; rw [project, ite_eq_right h]
        rw [sum_mul]
        refine sum_congr rfl fun e he => ?_
        simp only [distribute,(mem_filter.mp he).2]
      rw [eq]
      by_cases hz : project p x a = 0
      · rw [hz, zero_mul]
        exact le_antisymm (hφ a) ((hle a).trans hz.le)
      · exact mul_div_cancel₀ _ hz
  · intro e
    unfold distribute
    refine ⟨mul_nonneg (hx e) (div_nonneg (hφ _) (hu _)),
      mul_le_of_le_one_right (hx e) ?_⟩
    rcases (hu (ends p e)).eq_or_lt with h|h
    · simp [← h]
    · exact (div_le_one h).mpr (hle _)

omit [Fintype V] [DecidableEq U] in
theorem distribute_full {p : U → V} {x : Amount U} {φ : Amount V}
    (hx : ∀ e, 0 ≤ x e) {e : U × U} (hne : p e.1 ≠ p e.2)
    (h : φ (ends p e) = project p x (ends p e)) : distribute p x φ e = x e := by
  unfold distribute
  rw [h]
  by_cases hz : x e = 0
  · rw [hz,zero_mul]
  · have hp : 0 < project p x (ends p e) := by
      rw [project,ite_eq_right (show (ends p e).1 ≠ (ends p e).2 from hne)]
      exact lt_of_lt_of_le ((hx e).lt_of_ne (Ne.symm hz))
        (single_le_sum (fun j _ => hx j) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
    rw [div_self hp.ne',mul_one]

/-- Every label retains its own total, including when several arcs have
identical quotient endpoints. -/
theorem exists_labelled_split {x : Amount U} (hx : TourFeasible x)
    {p : U → V} (hp : Function.Surjective p) {rank : V → ℕ} {N : Finset V}
    (hs : Supports rank N (project p x)) :
    ∃ y : Amount U, (∀ e, 0 ≤ y e ∧ y e ≤ x e) ∧
      (∀ i j, rank (p i) < rank (p j) → y (i,j) = x (i,j)) ∧
      (∀ i j, rank (p j) < rank (p i) → y (i,j) = 0) ∧
      Split rank N (project p x) (project p y) ∧
      Split rank N (rev (project p x)) (rev (project p (x - y))) := by
  have hpx := project_feasible hx hp
  obtain ⟨φ,sp⟩ := exists_split hpx hs
  obtain ⟨he,hb⟩ := distribute_spec hx.nonneg sp.nonneg sp.le
  let y := distribute p x φ
  have sub : project p (x - y) = project p x - project p y := by
    funext a
    by_cases h : a.1 = a.2 <;> simp [h,project,sum_sub_distrib]
  refine ⟨y,hb,?_,?_,he.symm ▸ sp,?_⟩
  · intro i j h
    exact distribute_full hx.nonneg (fun e => h.ne (congrArg rank e)) (sp.increasing _ _ h)
  · intro i j h
    simp [y,distribute,ends,sp.decreasing _ _ h]
  · rw [sub,show project p y = φ from he]
    exact sp.reversed hpx

end ATSP.Rank
