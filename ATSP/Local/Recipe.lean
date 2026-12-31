/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Simple
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The three low-scale routings on individual labels

The private transition can be a general coupling of the required
marginals. The outside transition is either an independent pair or a
moving gate with the same marginals.
-/

@[expose] public section
namespace ATSP.Local
open Finset Scale.Ports

variable {V : Type*} [Fintype V] {cap : Port V → ℚ} {τ d : ℚ}

structure Stock (cap : Port V → ℚ) (τ d : ℚ) where
  H : Port V → ℚ
  T : Port V → ℚ
  Z : Port V → ℚ
  heads : Probability H
  tails : Probability T
  upper : Probability Z
  sideH : ∀ q, 0 < H q → q.1 = true ∧ q.2.1 = true
  sideT : ∀ q, 0 < T q → q.1 = false ∧ q.2.1 = true
  sideZ : ∀ q, 0 < Z q → q.2.1 = false
  allH : ∀ a, d*H (true,true,a) = cap (true,true,a)
  someT : ∀ a, d*T (false,true,a) ≤ cap (false,true,a)
  someZ : ∀ p, τ*Z p ≤ cap p
  amount : 0 ≤ d ∧ d ≤ τ

inductive Form
  | plain | first | second
  deriving DecidableEq

namespace Stock
variable (s : Stock cap τ d) (k : Form)

def A (p : Port V) := if k = .second then s.T p else s.Z p
def B (p : Port V) := if k = .first then s.H p else s.Z p
def R (p : Port V) := if k = .second then s.Z p else s.T p
def L (p : Port V) := if k = .first then s.Z p else s.H p

theorem hA : Probability (s.A k) := by
  cases k
  · exact s.upper
  · exact s.upper
  · exact s.tails

theorem hB : Probability (s.B k) := by
  cases k
  · exact s.upper
  · exact s.heads
  · exact s.upper

theorem hR : Probability (s.R k) := by
  cases k
  · exact s.tails
  · exact s.tails
  · exact s.upper

theorem hL : Probability (s.L k) := by
  cases k
  · exact s.heads
  · exact s.upper
  · exact s.heads

def useAt (p : Port V) := τ*s.Z p + d*s.H p + d*s.T p

theorem disjoint (p : Port V) (hp : p.2.1 = true) : s.Z p = 0 :=
  (s.upper.nn p).eq_or_lt.elim Eq.symm fun h => False.elim (Bool.noConfusion (hp.symm.trans (s.sideZ p h)))

theorem usedH (a : V × V) : s.useAt (true,true,a) = cap (true,true,a) := by
  have ht : s.T (true,true,a) = 0 := (s.tails.nn _).eq_or_lt.elim Eq.symm fun h =>
    False.elim (Bool.noConfusion (s.sideT _ h).1)
  simp only [useAt,s.disjoint (true,true,a) rfl,ht,s.allH,mul_zero,zero_add,add_zero]

theorem usedT (a : V × V) : s.useAt (false,true,a) = d*s.T (false,true,a) := by
  have hh : s.H (false,true,a) = 0 := (s.heads.nn _).eq_or_lt.elim Eq.symm fun h =>
    False.elim (Bool.noConfusion (s.sideH _ h).1)
  simp only [useAt,s.disjoint (false,true,a) rfl,hh,mul_zero,zero_add]

theorem usedZ (b : Bool) (a : V × V) : s.useAt (b,false,a) = τ*s.Z (b,false,a) := by
  have hh : s.H (b,false,a) = 0 := (s.heads.nn _).eq_or_lt.elim Eq.symm fun h =>
    False.elim (Bool.noConfusion (s.sideH _ h).2)
  have ht : s.T (b,false,a) = 0 := (s.tails.nn _).eq_or_lt.elim Eq.symm fun h =>
    False.elim (Bool.noConfusion (s.sideT _ h).2)
  simp only [useAt,hh,ht,mul_zero,add_zero]

theorem space (p : Port V) : s.useAt p ≤ cap p := by
  rcases p with ⟨b,_|_,a⟩
  · exact (s.usedZ b a).trans_le (s.someZ _)
  · cases b
    · exact (s.usedT a).trans_le (s.someT a)
    · exact (s.usedH a).le

structure Joint where
  pair : Port V → Port V → ℚ
  nn : ∀ p q, 0 ≤ pair p q
  row : ∀ p, ∑ q, pair p q = s.R k p
  col : ∀ q, ∑ p, pair p q = s.L k q

def product : Joint s k where
  pair p q := s.R k p * s.L k q
  nn p q := mul_nonneg ((s.hR k).nn p) ((s.hL k).nn q)
  row p := by rw [← mul_sum,(s.hL k).total,mul_one]
  col q := by rw [← sum_mul,(s.hR k).total,one_mul]

end Stock
end ATSP.Local
