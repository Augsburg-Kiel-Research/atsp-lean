/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Normal
public import ATSP.Certificate.Tour.ConditionalReturn
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Exact prices of all fractional gate selections

Every identity is rational. The only parameter shared by the linear
terms is the mass θ of the scaled optional transition.
-/

@[expose] public section
namespace ATSP.Local
open Finset Scale.Ports ATSP.Certificate.Tour.Table

variable {V : Type*} [Fintype V] {cap : Local.Port V → ℚ} {τ d σ : ℚ}

def Savings (D : V → V → ℚ) (m : Local.Port V → Local.Port V → ℚ) :=
  ∑ p, ∑ q, m p q * (1-D p.2.2.2 q.2.2.2)

def independentSaving (D : V → V → ℚ) (h t : Local.Port V → ℚ) :=
  avg h fun p => avg t fun q => 1-D p.2.2.2 q.2.2.2

theorem independent_eq (D : V → V → ℚ) (h t : Local.Port V → ℚ) :
    Savings D (fun p q => h p * t q) = independentSaving D h t := by
  simp only [Savings,independentSaving,avg,mul_assoc,mul_sum]

theorem fixed_bill (D : V → V → ℚ) {m : Local.Port V → Local.Port V → ℚ}
    (unit : ∑ p, ∑ q, m p q = 1) (L σ d : ℚ) :
    ∑ p, ∑ q, L*D p.2.2.2 q.2.2.2 * (σ * (d*m p q)) =
      L*(σ*d)*(1-Savings D m) := by
  have eq : Savings D m = 1 - ∑ p, ∑ q, m p q * D p.2.2.2 q.2.2.2 := by
    simp only [Savings,mul_sub,mul_one,sum_sub_distrib,unit]
  rw [eq,sub_sub_cancel]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem arm_bill {P : Local.Port V → ℚ} (h : Probability P) (I L σ d : ℚ)
    (D : Local.Port V → ℚ) :
    ∑ p, σ * (d*P p) * (L*D p) = L*(σ*d)*(I-avg P (fun p => I-D p)) := by
  rw [avg_sub,avg_const h,sub_sub_cancel,avg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

structure Saving (V : Type*) where
  D : V → V → ℚ
  i : V
  j : V
  I : ℚ
  O : ℚ

namespace Saving
variable (a : Saving V)

def r (h : Local.Port V → ℚ) := avg h fun p => a.I-a.D p.2.2.2 a.i
def t (h : Local.Port V → ℚ) := avg h fun p => a.O-a.D a.j p.2.2.2

def compulsory (s : Stock cap τ d) (k : Form) (θ : ℚ) :=
  (1-θ)*(a.r s.Z + a.t s.Z) + θ*(a.r (s.A k) + a.t (s.B k))

def outside (s : Stock cap τ d) (move : Bool) :=
  if move then a.r s.H + a.t s.T else independentSaving a.D s.H s.T

variable [DecidableEq V]

theorem single_bill (P : Local.Port V → ℚ) (h : Probability P)
    (fit : Selection cap τ (fun p => τ * P p)) (W L : ℚ) (unit : σ*τ = 1) :
    (Rates.special W L (a.I+a.O) a.D a.i a.j false).invoice
      ((single (fun p => τ*P p)).compile (single_fit fit)) σ =
      L*(W+(a.I+a.O)-(a.r P + a.t P)) := by
  rw [Rates.special_eq]
  simp only [single,Bool.false_eq_true,↓reduceIte,mul_zero,Pi.zero_apply,sum_const_zero,add_zero]
  rw [arm_bill h a.I L σ τ (fun p => a.D p.2.2.2 a.i),
    arm_bill h a.O L σ τ (fun p => a.D a.j p.2.2.2),unit]
  unfold r t
  ring

theorem joint_bill {s : Stock cap τ d} {k : Form} (J : s.Joint k) (move : Bool)
    (W L : ℚ) (unit : σ*τ = 1) :
    (Rates.special W L (a.I+a.O) a.D a.i a.j move).invoice (J.plan move) σ =
      L*(W+(a.I+a.O) + σ*d*(2-a.outside s move-Savings a.D J.pair) -
        (if move then 0 else a.compulsory s k (σ*d))) := by
  have ht : ∑ p, ∑ q, J.pair p q = 1 := by simp only [J.row,(s.hR k).total]
  have hi : ∑ p, ∑ q, s.H p * s.T q = 1 := by
    simp only [← mul_sum,s.tails.total,mul_one,s.heads.total]
  have hsub : σ*(τ-d) = 1-σ*d := by rw [mul_sub,unit]
  rw [Stock.Joint.plan,Rates.special_eq]
  cases move
  · simp only [Stock.Joint.frame,Bool.false_eq_true,↓reduceIte,sum_const_zero,
      mul_zero,add_zero]
    simp only [mul_add,add_mul,sum_add_distrib]
    simp only [mul_assoc d (s.H _) (s.T _)]
    rw [fixed_bill a.D ht L σ d,fixed_bill a.D hi L σ d,independent_eq,
      arm_bill s.upper a.I L σ (τ-d) (fun p => a.D p.2.2.2 a.i),
      arm_bill (s.hA k) a.I L σ d (fun p => a.D p.2.2.2 a.i),
      arm_bill s.upper a.O L σ (τ-d) (fun p => a.D a.j p.2.2.2),
      arm_bill (s.hB k) a.O L σ d (fun p => a.D a.j p.2.2.2),unit,hsub]
    simp only [outside,Bool.false_eq_true,↓reduceIte,compulsory,r,t]
    ring
  · simp only [Stock.Joint.frame,↓reduceIte,add_zero,← mul_sum,s.heads.total,mul_one]
    rw [fixed_bill a.D ht L σ d,arm_bill s.heads a.I L σ d (fun p => a.D p.2.2.2 a.i),
      arm_bill s.tails a.O L σ d (fun p => a.D a.j p.2.2.2),unit]
    simp only [outside,↓reduceIte,r,t]
    ring

end Saving
end ATSP.Local
