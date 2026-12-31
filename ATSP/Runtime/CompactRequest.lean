/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Compact
public import ATSP.Local.Forest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # One independent LP query per first potentially low node

All query inputs refer to the unadjusted regional flows. Thus the
bit length of an answer in one subtree does not enter the size bound
on another query. Reversed answers are translated back to lower flows.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
namespace ATSP.Runtime.Compact
open Finset Deletion Rank Local

variable {V : Type*} [DecidableEq V] [Fintype V] {T N S B : Finset V}
    {x φ : Amount V} {ρ : V → ℕ} {Y : Prices.Shore B → ℚ} {n : ℕ}
    {f : Fin n → Node x Y} {F : Control f S} {i : Fin n}

def request (x φ : Amount V) (T : Finset V) : Input V :=
  if outgoing φ T < 1/2 then subtree T x φ (1 - outgoing φ T)
  else subtree T (rev x) (opposite x φ) (1 - outgoing (opposite x φ) T)

def reply (x φ : Amount V) (T : Finset V) (z : Col V → ℚ) : Amount V :=
  if outgoing φ T < 1/2 then project z else opposite (rev x) (project z)

omit [DecidableEq V] in
theorem div_opposite (x φ : Amount V) (v : V) :
    div (opposite x φ) v = div φ v - div x v := by
  simp only [opposite,rev,div,Pi.sub_apply,sum_sub_distrib]
  ring

theorem solve_request (hx : TourFeasible x) (sp : Split ρ N x φ)
    (ht : T.Nonempty) (hp : T ≠ univ) (sub : T ⊆ N)
    (rank : ∀ i ∈ T, ∀ j ∈ T, ρ i = ρ j) (hn : ¬High x φ T) :
    (∃ z, (request x φ T).Feasible z) ∧ ∀ z, (request x φ T).Feasible z →
      let u := reply x φ T z
      Subtree.Fixed T x φ u ∧ Split ρ N x u ∧ Protected T x φ u := by
  have hh := sp.half_exit hx sub ht hp
  change 1/2 ≤ outgoing φ T ∨ 1/2 ≤ outgoing (opposite x φ) T at hh
  by_cases lo : outgoing φ T < 1/2
  · simp only [request,reply,ite_eq_left lo]
    obtain ⟨feas,read⟩ := low_solver hx sp ht hp sub rank lo
    refine ⟨feas,fun z hz => ?_⟩
    obtain ⟨fixed,hsp,_,h⟩ := read z hz
    exact ⟨fixed,hsp,fun _ => h,fun he => False.elim (he.not_ge (hh.resolve_left lo.not_ge))⟩
  have hr : outgoing (opposite x φ) T < 1/2 := lt_of_not_ge fun h => hn ⟨le_of_not_gt lo,h⟩
  simp only [request,reply,ite_eq_right lo]
  obtain ⟨feas,read⟩ := low_solver (rev_feasible hx) (sp.reversed hx) ht hp sub rank hr
  refine ⟨feas,fun z hz => ?_⟩
  obtain ⟨fixed,_,hsp,h⟩ := read z hz
  refine ⟨⟨hsp.nonneg,hsp.le,?_,?_⟩,hsp,fun he => False.elim (lo he),fun _ => h⟩
  · intro a ha
    have eq := fixed.same (a.2,a.1) (fun h => ha ⟨h.2,h.1⟩)
    change rev x (a.2,a.1) - project z (a.2,a.1) = _
    rw [eq]
    exact congrFun (opposite_twice x φ) a
  · intro v
    rw [div_opposite,fixed.balance]
    change div (opposite x φ) v - div (rev x) v = _
    rw [div_opposite,hx.balance,(rev_feasible hx).balance,sub_zero,sub_zero]

instance (F : Control f S) (i : Fin n) : Decidable (First F i) := by
  unfold First Clear High Control.Above
  infer_instance

def queries (F : Control f S) := univ.filter (First F)

theorem query_count (F : Control f S) :
    (queries F).card + S.card ≤ Fintype.card V := by
  have h : (queries F).card ≤ n := by simpa using card_le_univ (queries F)
  exact (Nat.add_le_add_right h _).trans F.schedule.size

def Answers (F : Control f S) (z : Fin n → Col V → ℚ) :=
  ∀ i ∈ queries F, (request x (F.lower i) (f i).zone).Feasible (z i)

def changeTo (F : Control f S) (z : Fin n → Col V → ℚ) (i : Fin n) :=
  reply x (F.lower i) (f i).zone (z i)

theorem one_query (hi : First F i) :
    (∃ z, (request x (F.lower i) (f i).zone).Feasible z) ∧
    ∀ z, (request x (F.lower i) (f i).zone).Feasible z →
      let u := reply x (F.lower i) (f i).zone z
      Subtree.Fixed (f i).zone x (F.lower i) u ∧
        Split (level (F.W i)) (ActiveSet f (F.W i)) x u ∧ Protected (f i).zone x (F.lower i) u := by
  have rank (v) (hv : v ∈ (f i).zone) : level (F.W i) v = 1 :=
    ite_eq_left ((F.owner i).2.1 hv)
  exact solve_request F.feasible (F.split _) (f i).block.inhabited (F.proper i)
    (active_subset (F.owner i)) (fun v hv w hw => (rank v hv).trans (rank w hw).symm) hi.2

theorem answers_exist (F : Control f S) : ∃ z, Answers F z := by
  have one (i) : ∃ z, i ∈ queries F →
      (request x (F.lower i) (f i).zone).Feasible z := by
    by_cases h : i ∈ queries F
    · obtain ⟨z,hz⟩ := (one_query (mem_filter.mp h).2).1
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hi => False.elim (h hi)⟩
  choose z hz using one
  exact ⟨z,hz⟩

theorem request_bits {k : ℕ} (T : Finset V) (x φ : Amount V)
    (hx : ∀ e, Bits (x e) k) (hφ : ∀ e, Bits (φ e) k) (r : Row V) :
    Bits ((request x φ T).rhs r) (rhsLength (Fintype.card V) (k+k+1)) := by
  unfold request
  split
  · exact subtree_bits T x φ (fun e => (hx e).mono (by omega))
      (fun e => (hφ e).mono (by omega)) r
  · exact subtree_bits T (rev x) (opposite x φ)
      (fun e => (hx e.swap).mono (by omega)) (fun e => (hx e.swap).sub (hφ e.swap)) r

end ATSP.Runtime.Compact
