/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Arms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Three independent samples from a finite rational law -/

@[expose] public section
namespace ATSP.Path.Ports
open Finset

variable {V F : Type*} [Fintype F] (Q : Ports V F)

theorem mul_right (k : ℚ) (f : V → ℚ) :
    Q.mean (fun i => f i * k) = Q.mean f * k := by
  simp only [mean,sum_mul,mul_assoc]

theorem comm (f : V → V → ℚ) :
    Q.mean (fun i => Q.mean (f i)) = Q.mean (fun j => Q.mean (fun i => f i j)) :=
  between_comm _ _ _

theorem le_mean {f : V → ℚ} {k : ℚ} (h : ∀ i, k ≤ f i) : k ≤ Q.mean f :=
  (Q.const _).symm.trans_le (Q.mono h)

theorem mean_le {f : V → ℚ} {k : ℚ} (h : ∀ i, f i ≤ k) : Q.mean f ≤ k :=
  (Q.mono h).trans_eq (Q.const _)

def triple (g : V → V → V → ℚ) := Q.mean fun i => Q.mean fun j => Q.mean (g i j)

theorem triple_const (k : ℚ) : Q.triple (fun _ _ _ => k) = k := by
  simp only [triple,const]

theorem triple_add (f g : V → V → V → ℚ) :
    Q.triple (fun i j k => f i j k + g i j k) = Q.triple f + Q.triple g := by
  simp only [triple,add]

theorem triple_sub (f g : V → V → V → ℚ) :
    Q.triple (fun i j k => f i j k - g i j k) = Q.triple f - Q.triple g := by
  simp only [triple,sub]

theorem triple_mul (t : ℚ) (f : V → V → V → ℚ) :
    Q.triple (fun i j k => t * f i j k) = t * Q.triple f := by
  simp only [triple,mul]

theorem triple_product (f : V → ℚ) :
    Q.triple (fun i j k => f i * f j * f k) = Q.mean f ^ 3 := by
  rw [triple]
  simp only [mul,mul_right]
  ring

theorem triple_mono {f g : V → V → V → ℚ} (h : ∀ i j k, f i j k ≤ g i j k) :
    Q.triple f ≤ Q.triple g :=
  Q.mono fun i => Q.mono fun j => Q.mono fun k => h i j k

theorem triple_swap (f : V → V → V → ℚ) :
    Q.triple (fun i j k => f j i k) = Q.triple f :=
  (Q.comm (fun i j => Q.mean (f i j))).symm

theorem triple_cycle (f : V → V → V → ℚ) :
    Q.triple (fun i j k => f k i j) = Q.triple f := by
  rw [← Q.triple_swap f]
  unfold triple
  refine congrArg Q.mean (funext fun i => ?_)
  exact (Q.comm fun j k => f j i k).symm

theorem triple_same (f : V → ℚ) :
    Q.triple (fun i _ _ => f i) = Q.mean f := by
  simp only [triple,const]

theorem triple_last (f : V → ℚ) :
    Q.triple (fun _ _ k => f k) = Q.mean f := by
  simp only [triple,const]

end ATSP.Path.Ports
