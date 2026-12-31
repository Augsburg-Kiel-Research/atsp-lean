/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.FluxMarks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Marked flux balance at every deletion depth -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled.Observation
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S M : Finset V} {Y : Prices.Shore B → ℚ}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512
variable (s : Observation F D M)


open scoped Classical

def voltage (i : Fin n) (p : D.port) : ℚ := if s.markPort i p then 1 else 0

theorem measure_left (i : Fin n) (e : D.E) :
    s.l e*s.voltage i (D.line.wire e).1 =
      if outsideL i e.2 then (if D.left e ∈ (f i).zone ∩ M then s.l e else 0) else 0 := by
  by_cases h : s.l e = 0
  · simp [h]
  · simp [voltage,s.port_left h,ite_and,mul_ite]

theorem measure_right (i : Fin n) (e : D.E) :
    s.r e*s.voltage i (D.line.wire e).2 =
      if outsideR i e.2 then (if D.right e ∈ (f i).zone ∩ M then s.r e else 0) else 0 := by
  by_cases h : s.r e = 0
  · simp [h]
  · simp [voltage,s.port_right h,ite_and,mul_ite]

theorem flux_wire (i : Fin n) (a : D.Label) (k : Fin (n+n+1)) :
    s.l (a,k)*s.voltage i (D.line.wire (a,k)).1 -
    s.r (a,k)*s.voltage i (D.line.wire (a,k)).2 =
    (if k = output i.castSucc then
      (if a.1.1 ∈ (f i).zone ∩ M then s.l (a,k) else 0) else 0) -
    (if k = input i.castSucc then
      (if a.1.2 ∈ (f i).zone ∩ M then s.r (a,k) else 0) else 0) := by
  rw [s.measure_left,s.measure_right]
  dsimp only
  have hx : output i.castSucc ≤ Layout.center n := Nat.sub_le _ _
  have hy : Layout.center n ≤ input i.castSucc := Nat.le_add_right _ _
  by_cases h : k < output i.castSucc ∨ input i.castSucc < k
  · have hl : outsideL i k := h.imp_left le_of_lt
    have hr : outsideR i k := h.imp_right le_of_lt
    have hn : k ≠ Layout.center n := by omega
    have hs : D.left (a,k) = D.right (a,k) := by
      rw [Ledger.left,Ledger.right,Line.left,Line.right]
      simp only [le_iff_lt_or_eq,hn,or_false]
    rw [ite_eq_left hl,ite_eq_left hr,hs,s.agree _ (Or.inl hn),
      ite_eq_right (by omega : k ≠ output i.castSucc),
      ite_eq_right (by omega : k ≠ input i.castSucc),sub_self,sub_self]
  · have hl : outsideL i k ↔ k = output i.castSucc := by unfold outsideL; omega
    have hr : outsideR i k ↔ k = input i.castSucc := by unfold outsideR; omega
    simp only [hl,hr]
    congr 1
    · split
      · rename_i he
        subst k
        rw [Ledger.left,Line.left,ite_eq_left hx]
        rfl
      · rfl
    · split
      · rename_i he
        subst k
        rw [Ledger.right,Line.right,ite_eq_right (not_lt.mpr hy)]
        rfl
      · rfl

theorem flux (i : Fin n) :
    (∑ a : D.Label, if a.1.1 ∈ (f i).zone ∩ M then s.l (a,output i.castSucc) else 0) =
    ∑ a : D.Label, if a.1.2 ∈ (f i).zone ∩ M then s.r (a,input i.castSucc) else 0 := by
  have hb := sub_eq_zero.mpr (s.bal (s.voltage i))
  rw [← sum_sub_distrib,Fintype.sum_prod_type] at hb
  simp only [s.flux_wire,sum_sub_distrib] at hb
  simpa using sub_eq_zero.mp hb

end ATSP.Scaled.Observation
