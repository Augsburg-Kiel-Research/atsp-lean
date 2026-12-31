/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Routed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # The common local invoice for all scaled networks

Each gate has a central charge. Each incident wire has an arm charge
depending only on its true vertex and the gate. The movement allowance
shifts between central arcs. Fixed transitions have zero arm charges.
-/

@[expose] public section
namespace ATSP.Local
open Finset

structure Rates (V : Type*) where
  core : G V → ℚ
  left : V → G V → ℚ
  right : V → G V → ℚ

namespace Rates
variable {V : Type*} [Fintype V] {cap : Port V → ℚ} {τ : ℚ}

def invoice (r : Rates V) (p : Plan cap τ) (σ : ℚ) :=
  (∑ q, ∑ g, σ * p.arrive q g * r.left q.2.2.2 g) +
  (∑ q, ∑ g, σ * p.depart q g * r.right q.2.2.2 g) +
  ∑ g, r.core g * (σ * p.load g)

def flat (W L : ℚ) : Rates V :=
  ⟨fun g => match g with
     | .inl none => W+2*L
     | _ => L,
   fun _ _ => 0,fun _ _ => 0⟩
variable [DecidableEq V]

/-- Distances and both arm allowances are normalized. W is the
normalized toll of the selected walk, L is the diameter in price units. -/
def special (W L U : ℚ) (dist : V → V → ℚ) (i j : V) (move : Bool) : Rates V :=
  ⟨fun g => match g with
     | .inl none => L*(W + if move then U else 0)
     | .inl (some true) => L*(1-U)
     | .inl (some false) => 0
     | .inr (p,q) => L*dist p.2.2.2 q.2.2.2,
   fun v g => if g = Sum.inl (if move then some true else none)
     then L*dist v i else 0,
   fun v g => if g = Sum.inl (if move then some true else none)
     then L*dist j v else 0⟩


theorem central (w : Frame V) (h : w.Fits cap τ) (r : Rates V) (σ : ℚ) :
    (∑ g, r.core g * (σ * (w.compile h).load g)) =
      r.core (.inl none) * (σ * τ) +
      r.core (.inl (some true)) * (σ * ∑ p, w.outside p) +
      ∑ p, ∑ q, r.core (.inr (p,q)) * (σ * w.pairs p q) := by
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_bool,Fintype.sum_prod_type]
  simp only [Plan.load,(w.compile h).compulsory]
  have unused : ∑ p, (w.compile h).arrive p (.inl (some false)) = 0 :=
    sum_eq_zero fun p _ => ((w.compile h).unused p).1
  have pair (p q : Port V) : ∑ a, (w.compile h).arrive a (.inr (p,q)) = w.pairs p q :=
    w.first p q
  simp only [pair,unused,mul_zero,add_zero]
  rfl

theorem flat_eq (w : Frame V) (h : w.Fits cap τ) (W L σ : ℚ) :
    (flat W L).invoice (w.compile h) σ = (W+2*L)*(σ*τ) +
      L*(σ*∑ p, w.outside p) + L*(σ*∑ p, ∑ q, w.pairs p q) := by
  rw [invoice,central]
  simp only [flat,mul_zero,sum_const_zero,zero_add,mul_sum]

theorem special_eq (w : Frame V) (h : w.Fits cap τ)
    (W L U σ : ℚ) (dist : V → V → ℚ) (i j : V) (move : Bool) :
    (special W L U dist i j move).invoice (w.compile h) σ =
      (∑ p, σ * (if move then w.outside p else w.enter p) * (L*dist p.2.2.2 i)) +
      (∑ p, σ * (if move then w.restore p else w.leave p) * (L*dist j p.2.2.2)) +
      (L*(W + if move then U else 0) * (σ*τ) + L*(1-U)*(σ*∑ p, w.outside p) +
        ∑ p, ∑ q, L*dist p.2.2.2 q.2.2.2 * (σ * w.pairs p q)) := by
  rw [invoice,central]
  congr 2
  · exact sum_congr rfl fun p _ => by
      cases move <;> simp [special,Frame.compile,Frame.arrive]
  · exact sum_congr rfl fun p _ => by
      cases move <;> simp [special,Frame.compile,Frame.depart]

end Rates
end ATSP.Local
