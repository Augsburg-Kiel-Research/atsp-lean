/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.GateProof
public import ATSP.Local.Lines
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The three path-gate actions and their savings -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open ATSP.Certificate.Tour ATSP.Certificate.Tour.Table ATSP.Scale.Ports

/-- Only the mass ceiling enters the construction of the two systems of labels. -/
def row : Scales.Row := ⟨0,0,0,5000000000,.first,0,0⟩

theorem bounds : Table.Bounds row := by
  constructor <;> norm_num [row,Table.rate,Table.U,Scales.unit]

theorem half : Table.rate row.e = 1/2 := by norm_num [row,Table.rate,Table.U,Scales.unit]

variable {I O U : Type*} [Fintype I] [Fintype O] {r : Scales.Row}
    {L : Table.Labels I U r} {R : Table.Labels O U r} {G : Table.Geometry U}
    (M : Table.Model L R G) (a b : U)

theorem product_in :
    D1.eval ((M.names a b).point 0 0) = gap L R G := by
  change (Table.t.into .u).eval _ = _
  rw [into_eq,Names.point_profile,← (M.distances a b).in_eq]
  let f (i j) := 1-G.length i j
  refine Eq.trans ?_ (M.port_average a b (fun i => R.lowGain (f i)) .u)
  exact sum_congr rfl fun w _ =>
    congrArg ((M.law a b w) * ·) (M.port_average a b (f (Model.draw L R G a b Table.u w)) .t)

theorem product_out :
    D2.eval ((M.names a b).point 0 0) =
      avg R.lower fun j => avg L.lower fun i => 1-G.length (R.loc j) (L.loc i) := by
  change (Table.u.into .t).eval _ = _
  rw [into_eq,Names.point_profile,← (M.distances a b).in_eq]
  let f (i j) := 1-G.length i j
  refine Eq.trans ?_ (M.port_average a b (fun i => L.lowGain (f i)) .t)
  exact sum_congr rfl fun w _ =>
    congrArg ((M.law a b w) * ·) (M.port_average a b (f (Model.draw L R G a b Table.t w)) .u)

def Gives (u v : U) (k : Code) :=
  let z := (M.names a b).point 0 0
  let i := M.value a b u
  let j := M.value a b v
  0 ≤ yAt i j k ∧ zAt i j k = 0 ∧ reduce M u v ≤ xAt z i j k + yAt i j k

/-- Either keep the better upper half on the fixed pair, or move both lower arms. -/
theorem code_exists (u v : U) : ∃ k, Gives M a b u v k := by
  have hp := ((M.input u).P_range (G.r_range u)).1
  have hq := ((M.output v).P_range (G.t_range v)).1
  have t : reduce M u v ≤ raw M u v := min_le_right 2 (raw M u v)
  unfold raw at t
  rcases le_total (L.lowGain (G.r u) + R.lowGain (G.t v))
    (max (M.input u).P (M.output v).P + delta L R G) with h|h
  · rw [max_eq_left h] at t
    rw [add_comm,delta,← product_in M a b,← product_out M a b] at t
    rcases le_total (M.input u).P (M.output v).P with q|q
    · rw [max_eq_right q] at t
      exact ⟨.Q,hq,rfl,t⟩
    · rw [max_eq_left q] at t
      exact ⟨.P,hp,rfl,t⟩
  rw [max_eq_right h] at t
  have hn : 0 ≤ D2.eval ((M.names a b).point 0 0) := by
    rw [product_out]
    have he (i j) : 0 ≤ 1-G.length i j ∧ 1-G.length i j ≤ 1 :=
      ⟨sub_nonneg.mpr (G.range i j).2,sub_le_self _ (G.range i j).1⟩
    exact (avg_range R.lower_law (fun j => avg_range L.lower_law
      (fun i => he (R.loc j) (L.loc i)))).1
  exact ⟨.m,le_rfl,rfl,((t.trans (le_add_of_nonneg_right hn)).trans
    (le_add_of_nonneg_right (show (0:ℚ) ≤ 0 from le_rfl)))⟩

theorem family_le (n m : ℕ) : familySize n m ≤ budget n m :=
  Nat.add_le_add_left (Nat.mul_le_mul_left m
    ((Nat.le_add_right (card n) ((n*n+2)*m)).trans (Nat.le_add_right _ (Local.count n m)))) _

end ATSP.Path.Short
