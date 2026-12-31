/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.RootFlows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-! # Assignment prices are bounded by a feasible circulation

Alternative proof of the LP comparison in Lemma 9 (Appendix E). Extend the
row prices to all vertices by a maximum of translated negative distances.
Deleting terminal i from that maximum defines a gap function for i. At each
vertex at most one gap is positive. We may therefore route independent
unit flows to the terminals without ever charging an arc more than once.
-/

@[expose] public section
namespace ATSP.Cover
open Finset Cslib.Algorithms.Lean.MaxFlow

variable {V : Type*} [Fintype V] {n : ℕ}

theorem potential_sum (p : V → ℚ) (x : Amount V) :
    price (fun i j => p j - p i) x = -∑ i, p i * div x i := by
  simp only [price, div, sub_mul, mul_sub, mul_sum, sum_sub_distrib, neg_sub]
  rw [sum_comm (f := fun i j => p j * x (i,j))]

theorem potential_flow {x f : Amount V} {s t : V} (p : V → ℚ)
    (hf : IsFeasibleRealFlow (fun i j => x (i,j)) s t f) (val : div f s = 1) :
    price (fun i j => p j - p i) f = p t - p s := by
  classical
  have he : (fun i j => p j - p i) =
      fun i j => (p j - p t) - (p i - p t) := by
    funext i j
    exact (sub_sub_sub_cancel_right _ _ _).symm
  rw [he, potential_sum (fun i => p i - p t),
    sum_eq_single_of_mem s (mem_univ _) ?_, val, mul_one, neg_sub]
  intro i _ hi
  by_cases ht : i = t
  · rw [ht, sub_self, zero_mul]
  · have h : div f i = 0 := hf.realNetOut_eq_zero hi ht
    rw [h, mul_zero]

variable [DecidableEq V]

theorem slack_cost {x : Amount V} (hx : TourFeasible x) (c : DirectedMetric V) (p : V → ℚ) :
    price (fun i j => c.cost i j + (p j - p i)) x = price c.cost x := by
  have h := potential_sum p x
  simp only [hx.balance, mul_zero, sum_const_zero, neg_zero] at h
  simp only [price, add_mul, sum_add_distrib] at h ⊢
  rw [h, add_zero]

theorem rotate_ne (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    intro h
    have hh := congrArg Fin.val h
    rw [coe_finRotate] at hh
    split at hh
    · next hi => rw [hi,Fin.val_last] at hh; omega
    · omega

omit [Fintype V] [DecidableEq V] in
/-- A common potential and one nonnegative gap for each terminal.
The final two conditions handle overlap and the terminal lower bounds. -/
theorem gaps (c : DirectedMetric V) (z : Fin n → V) (hn : 2 ≤ n)
    (a b : Fin n → ℚ) (dual : ∀ i j, i ≠ j → a i + b j ≤ c.cost (z i) (z j)) :
    ∃ (p : V → ℚ) (d : Fin n → V → ℚ),
      (∀ u v, 0 ≤ c.cost u v + (p v - p u)) ∧
      (∀ i u v, d i v - d i u ≤ c.cost u v + (p v - p u)) ∧
      (∀ i u, 0 ≤ d i u) ∧
      (∀ v, ∃ i, ∀ j, j ≠ i → d j v = 0) ∧
      (∀ i j, i ≠ j → a i + b i ≤ d i (z i) - d j (z i)) := by
  let w (i : Fin n) (v : V) := a i - c.cost (z i) v
  have h : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have h' (i : Fin n) : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),card_fin]
    omega
  choose best _ hbest using fun v => exists_max_image univ (fun j => w j v) h
  choose alt halt hmax using fun i v => exists_max_image (univ.erase i) (fun j => w j v) (h' i)
  let p (v : V) := w (best v) v
  let q (i : Fin n) (v : V) := w (alt i v) v
  let d (i : Fin n) (v : V) := p v - q i v
  have upper (i : Fin n) (v : V) : w i v ≤ p v := hbest v i (mem_univ _)
  have lower {j i : Fin n} (hji : j ≠ i) (v : V) : w j v ≤ q i v :=
    hmax i v j (mem_erase.mpr ⟨hji,mem_univ _⟩)
  have step (i : Fin n) (u v : V) : w i u ≤ w i v + c.cost u v := by
    unfold w
    linarith [c.triangle (z i) u v]
  refine ⟨p,d,?_,?_,fun i u => sub_nonneg.mpr (upper _ _),?_,?_⟩
  · intro u v
    have hpu : p u ≤ p v + c.cost u v :=
      (step (best u) u v).trans (add_le_add_left (upper _ _) _)
    linarith
  · intro i u v
    have hqu : q i u ≤ q i v + c.cost u v :=
      (step (alt i u) u v).trans (add_le_add_left (lower (mem_erase.mp (halt i u)).1 v) _)
    unfold d
    linarith
  · intro v
    refine ⟨best v,fun j hj => sub_eq_zero.mpr ?_⟩
    exact le_antisymm (lower (Ne.symm hj) v) (upper _ _)
  · intro i j hij
    have hqi : q i (z i) ≤ -b i := by
      have hh := dual (alt i (z i)) i (mem_erase.mp (halt i (z i))).1
      unfold q w
      linarith
    have hqj : a i ≤ q j (z i) := by
      simpa only [w,c.diag,sub_zero] using lower hij (z i)
    unfold d
    linarith

/-- Every feasible system of row and column prices for the loopless
assignment problem on distinct terminals is bounded by the cost of x. -/
theorem dual_bound (c : DirectedMetric V) {x : Amount V} (hx : TourFeasible x)
    (z : Fin n → V) (hz : Function.Injective z) (hn : 2 ≤ n)
    (a b : Fin n → ℚ) (dual : ∀ i j, i ≠ j → a i + b j ≤ c.cost (z i) (z j)) :
    ∑ i, a i + ∑ j, b j ≤ price c.cost x := by
  obtain ⟨p,d,hp,step,hnn,unique,terminal⟩ := gaps c z hn a b dual
  let ρ := finRotate n
  have shift (i : Fin n) : z (ρ i) ≠ z i := fun e => rotate_ne hn i (hz e)
  choose f hf hval using fun i =>
    ((tourFeasible_iff_rootFlows (z (ρ i)) x).mp hx).2.2.2 _ (shift i)
  have pay (u v : V) :
      ∑ i, (d i v - d i u) * f i (u,v) ≤ (c.cost u v + (p v - p u)) * x (u,v) := by
    obtain ⟨k,hk⟩ := unique v
    rw [← sum_erase_add _ _ (mem_univ k)]
    refine (add_le_of_nonpos_left ?_).trans
      (mul_le_mul (step k u v) ((hf k).2.1 u v) ((hf k).1 u v) (hp u v))
    refine sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg ?_ ((hf i).1 u v)
    rw [hk i (mem_erase.mp hi).1]
    exact sub_nonpos.mpr (hnn i u)
  have rearrange : ∑ i, d (ρ.symm i) (z i) = ∑ i, d i (z (ρ i)) := by
    rw [← Equiv.sum_comp ρ (fun i => d (ρ.symm i) (z i))]
    simp
  calc
    _ ≤ ∑ i, (d i (z i) - d (ρ.symm i) (z i)) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => terminal i _ ?_
      intro h
      exact rotate_ne hn i (by change ρ i = i; exact (congrArg ρ h).trans (ρ.apply_symm_apply i))
    _ = ∑ i, price (fun u v => d i v - d i u) (f i) := by
      rw [sum_sub_distrib,rearrange,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => (potential_flow (d i) (hf i) (hval i)).symm
    _ ≤ price (fun u v => c.cost u v + (p v - p u)) x := by
      unfold price
      rw [sum_comm]
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun v _ => pay u v
    _ = _ := slack_cost hx c p

end ATSP.Cover
