/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Stages
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conservation at bypasses and true vertices

Use arbitrary vertex potentials after contracting the central arcs.
Dedicated vertices at bypasses forbid a change of label between gates.
-/

@[expose] public section
namespace ATSP.Network
open Finset

theorem contract {U E G : Type*} [Fintype E] [Fintype G]
    {a : E → (U ⊕ G) × (U ⊕ G)} {z : E ⊕ G → ℚ}
    (h : Circulation (insertGates a) z) : Circulation a (z ∘ Sum.inl) := by
  intro π
  let p : U ⊕ G × Bool → ℚ := Sum.elim (π ∘ Sum.inl) fun q => π (.inr q.1)
  have he (v : U ⊕ G) (b : Bool) : p (port b v) = π v := by
    cases v <;> rfl
  have hc := h p
  rw [net,Fintype.sum_sum_type] at hc
  have eq (g : G) : p (.inr (g,false)) = p (.inr (g,true)) := rfl
  simp only [insertGates,Sum.elim_inl,Sum.elim_inr,he,eq,sub_self,mul_zero,
    sum_const_zero,add_zero] at hc
  exact hc

namespace Stages.Line

variable {V A G : Type*} {m : ℕ} [Fintype A] {L : Line V A G m} {z : Link A m → ℚ}

theorem breakdown (h : Circulation L.wire z) (π : Ports V A G m → ℚ) :
    (∑ a, (z (a,0) * π (.inl (.inl (L.arc a).1)) -
        z (a,Fin.last m) * π (.inl (.inl (L.arc a).2)))) +
    (∑ a, ∑ i, (z (a,i.succ) * π (L.tap a i true) -
        z (a,i.castSucc) * π (L.tap a i false))) = 0 := by
  rw [← h π,net,Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sub,sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun k => z (a,k) * π (L.wire (a,k)).1),
    Fin.sum_univ_castSucc (fun k => z (a,k) * π (L.wire (a,k)).2)]
  simp only [start,stop,before,after]
  ring

theorem endpoints (h : Circulation L.wire z) (π : V → ℚ) :
    (∑ a, z (a,0) * π (L.arc a).1) = ∑ a, z (a,Fin.last m) * π (L.arc a).2 := by
  let p : Ports V A G m → ℚ := Sum.elim (Sum.elim π (fun _ => 0)) (fun _ => 0)
  have ht (a : A) (i : Fin m) (b : Bool) : p (L.tap a i b) = 0 := by
    unfold tap
    cases L.action a i <;> rfl
  have he := breakdown h p
  simp only [ht,mul_zero,sub_zero,sum_const_zero,add_zero,sum_sub_distrib] at he
  exact sub_eq_zero.mp he

theorem bypass (h : Circulation L.wire z) {a : A} {i : Fin m}
    (hn : L.action a i = none) : z (a,i.castSucc) = z (a,i.succ) := by
  classical
  let p : Ports V A G m → ℚ := Sum.elim (Sum.elim (fun _ => 0)
    (fun q => if q.1 = a ∧ q.2 = i then 1 else 0)) (fun _ => 0)
  have ht (e : A) (j : Fin m) (b : Bool) :
      p (L.tap e j b) = if e = a ∧ j = i then 1 else 0 := by
    by_cases he : e = a ∧ j = i
    · obtain ⟨rfl,rfl⟩ := he
      simp [tap,hn,p]
    · unfold tap
      cases L.action e j <;> simp [he,p]
  have he := breakdown h p
  have empty (v : V) : p (.inl (.inl v)) = 0 := rfl
  simp only [ht,empty,mul_zero,sub_zero,sum_const_zero,zero_add,mul_ite,sum_sub_distrib] at he
  simpa [ite_and] using (sub_eq_zero.mp he).symm

/-- A contiguous sequence of bypasses preserves the whole amount, in
both tracing directions, including at the first and last segment. -/
theorem through (h : Circulation L.wire z) (a : A) (i j : Fin (m+1)) (hij : i ≤ j)
    (hn : ∀ k : Fin m, i ≤ k.castSucc → k.succ ≤ j → L.action a k = none) :
    z (a,i) = z (a,j) := by
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := le_antisymm hij (Fin.zero_le i)
    rw [this]
  | succ k ih =>
    rcases hij.eq_or_lt with rfl | lt
    · rfl
    have le : i ≤ k.castSucc := Nat.le_of_lt_succ lt
    exact (ih le (fun p hp hk => hn p hp (hk.trans Fin.castSucc_lt_succ.le))).trans (bypass h (hn k le le_rfl))

end Stages.Line
end ATSP.Network
