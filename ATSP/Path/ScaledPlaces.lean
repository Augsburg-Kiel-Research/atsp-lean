/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Adjusted
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact positions on the scaled open ledger -/

set_option synthInstance.maxSize 1024

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion ATSP.Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

variable {σ τ : ℚ}

namespace Adjusted
open Network.Stages
open scoped Classical
variable {B : Adjusted P Y σ τ} {z : B.Z}

structure Placement (B : Adjusted P Y σ τ) (z : B.Z) where
  free : B.clip.Free z
  a : B.G → Option V
  b : B.G → Option V
  input : ∀ i g, (B.line.wire i).2 = .inr g → B.clip.right z i ≠ 0 →
    a g = B.line.right B.center i
  output : ∀ i g, (B.line.wire i).1 = .inr g → Clip.left z i ≠ 0 →
    b g = B.line.left B.center i
  witness : ∀ g, Clip.gateFlow z g ≠ 0 →
    (∃ i, (B.line.wire i).2 = .inr g ∧ B.clip.right z i ≠ 0) ∧
    (∃ j, (B.line.wire j).1 = .inr g ∧ Clip.left z j ≠ 0)

theorem placement (hz : B.graph.Free z) : Nonempty (Placement B z) := by
  have hh : B.clip.Free z := hz
  obtain ⟨a,b,ha,hb,hc⟩ := Clip.positions hh none
    (B.line.left B.center) (B.line.right B.center)
  refine ⟨hh,a,b,ha,hb,fun g hg => ?_⟩
  obtain ⟨⟨i,hi,hi',_⟩,⟨j,hj,hj',_⟩⟩ := hc g hg
  exact ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩

namespace Placement
variable (D : Placement B z)

def site : Hub V B.U B.G → V
  | .inr r => locate t r
  | .inl (.inl u) => (B.line.base B.center u).getD t
  | .inl (.inr (g,false)) => (D.a g).getD t
  | .inl (.inr (g,true)) => (D.b g).getD t

theorem tail (i : B.E) (hi : Clip.left z i ≠ 0) :
    D.site (Clip.ends (A := B.routing) i false) =
    (B.line.left B.center i).getD t := by
  change D.site (.inl (port true (B.line.wire i).1)) = _
  cases he : (B.line.wire i).1 with
  | inl u => rw [B.line.start_place _ he]; rfl
  | inr g => rw [← D.output i g he hi]; rfl

theorem head (i : B.E) (hi : B.clip.right z i ≠ 0) :
    D.site (Clip.ends (A := B.routing) i true) =
    (B.line.right B.center i).getD t := by
  change D.site (.inl (port false (B.line.wire i).2)) = _
  cases he : (B.line.wire i).2 with
  | inl u => rw [B.line.stop_place _ he]; rfl
  | inr g => rw [← D.input i g he hi]; rfl

theorem contacts (g : B.G) (hg : Clip.gateFlow z g ≠ 0) :
    ∃ q r : Local.Port (Option V), q.2.2.2 = D.a g ∧ r.2.2.2 = D.b g ∧
      0 < (B.D.p g.1).arrive q g.2 ∧ 0 < (B.D.p g.1).depart r g.2 := by
  obtain ⟨⟨i,hi,hi'⟩,⟨j,hj,hj'⟩⟩ := D.witness g hg
  rw [D.input i g hi hi',D.output j g hj hj']
  obtain ⟨q,hq,hq'⟩ := Ledger.right_port (D := B.D) hi
  obtain ⟨r,hr,hr'⟩ := Ledger.left_port (D := B.D) hj
  exact ⟨q,r,hq,hr,hq',hr'⟩

theorem stopped (i : B.E) (h : B.clip.cut i) :
    D.site (.inr (B.realArc i,B.o)) = (B.line.left B.center i).getD t ∧
    D.site (.inr (B.realArc i,!B.o)) = (B.line.right B.center i).getD t := by
  have e := ((B.cut _).mp h).1
  have he (o : Bool) (a : Arc V) : locate t (orient o a,o) = a.1.getD t ∧
      locate t (orient o a,!o) = a.2.getD t := by cases o <;> exact ⟨rfl,rfl⟩
  simp only [Line.left,Line.right,e,le_refl,lt_self_iff_false,ite_true,ite_false]
  exact he B.o i.1.1

theorem same (i : B.E) (h : ¬B.clip.cut i) : Clip.left z i = B.clip.right z i :=
  (ite_eq_right h).symm

theorem wire (i : B.E) (h : Clip.left z i ≠ 0) :
    D.site (B.clip.raw (.inl i)).1 = (B.line.left B.center i).getD t ∧
    D.site (B.clip.raw (.inl i)).2 =
      if B.clip.cut i then (B.line.left B.center i).getD t else (B.line.right B.center i).getD t := by
  refine ⟨D.tail i h,?_⟩
  rw [Clip.raw]
  by_cases hc : B.clip.cut i
  · rw [ite_eq_left hc,ite_eq_left hc]
    exact (D.stopped i hc).1
  · rw [ite_eq_right hc,ite_eq_right hc]
    exact D.head i ((same i hc).symm.trans_ne h)

theorem post (i : B.E) (h : z (.inr (.inl i)) ≠ 0) :
    D.site (B.clip.raw (.inr (.inl i))).1 = D.site (B.clip.raw (.inr (.inl i))).2 := by
  have hc : B.clip.cut i := by
    by_contra hn
    have hh := D.free.1.2.2.1 _ h
    simp [Clip.part,Clip.flow,hn] at hh
  have hd : B.clip.right z i ≠ 0 := (ite_eq_left hc).trans_ne h
  exact (D.stopped i hc).2.trans (D.head i hd).symm

end Placement
end Adjusted
end ATSP.Path.Rooted
