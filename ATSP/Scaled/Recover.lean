/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Ledger
public import ATSP.Deletion.Allocation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Recovering every linear charge on gate entrances and departures -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {T : Fin n → Finset V} {σ τ : ℚ}

namespace Ledger
variable (D : Ledger x T σ τ)

theorem per_end (i : Fin n) (b o : Bool) (f : V → Local.G V → ℚ) :
    (∑ a : D.Label, D.line.amount a *
       tapValue o (f (if b then a.1.2 else a.1.1)) (D.chooseGate i b a)) =
    ∑ l : Bool, ∑ e : V × V, ∑ g, σ * side (D.p i) o (b,l,e) g * f e.2 g := by
  let w (e : V × V) := f (if b then e.2 else e.1)
  have he (e : V × V) :
      ∑ t : D.positions, D.line.amount (e,t) * tapValue o (w e) (D.chooseGate i b (e,t)) =
      (∑ g, σ * side (D.p i) o (portAt b true e) g * w e g) +
        ∑ g, σ * side (D.p i) o (portAt b false e) g * w e g := by
    have h := Tile.recover (x := x) (e := e) (D.p i) (D.pair i) _ _ D.zero (D.sub i b e)
      (D.space i b e) o (w e)
    simp only [line,chooseGate,mul_assoc,← mul_sum,← mul_add]
    exact congrArg (σ * ·) h
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  let rev : (V × V) ≃ V × V := if b then Equiv.refl _ else Equiv.prodComm _ _
  refine Fintype.sum_equiv rev _ _ fun e => ?_
  cases b <;> exact he e

def localSum (o : Bool) (f : V → Key V n → ℚ) :=
  ∑ i, ∑ q, ∑ g, σ * side (D.p i) o q g * f q.2.2.2 (i,g)

theorem weighted (o : Bool) (f : V → Key V n → ℚ) :
    ∑ a, ∑ j, D.line.amount a * D.line.assign o
      (f (D.line.right (Layout.center n) (a,j.castSucc))) a j = D.localSum o f := by
  rw [sum_comm,Fin.sum_univ_add]
  have rev (w : Fin n → ℚ) : (∑ j, w j) = ∑ i : Fin n, w i.rev :=
    Fintype.sum_equiv Fin.revPerm _ _ fun _ => by simp
  rw [rev (fun j => ∑ a, D.line.amount a * D.line.assign o
    (f (D.line.right (Layout.center n) (a,(Fin.castAdd n j).castSucc))) a (Fin.castAdd n j)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv => rhs; rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  have h₁ : ∀ a, D.line.right (Layout.center n) (a,(Fin.natAdd n i).castSucc) =
      a.1.2 := fun _ => ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))
  have h₂ : ∀ a, D.line.right (Layout.center n) (a,(Fin.castAdd n i.rev).castSucc) =
      a.1.1 := fun _ => ite_eq_left i.rev.isLt
  have ass (w : Key V n → ℚ) (a : D.Label) (j : Fin (n+n)) :
      D.line.assign o w a j = tapValue o w (D.line.action a j) := by
    unfold Line.assign
    cases D.line.action a j <;> rfl
  have act (u) (a : Action (Local.G V)) :
      tapValue o (f u) (tag i a) = tapValue o (fun g => f u (i,g)) a := by
    cases a <;> cases o <;> rfl
  simp only [Fintype.sum_prod_type (α₁ := Bool),h₁,h₂,ass,head_eq,tail_eq,act]
  exact congrArg₂ (· + ·) (D.per_end i false o (fun v g => f v (i,g)))
    (D.per_end i true o (fun v g => f v (i,g)))

end Ledger

end ATSP.Scaled
