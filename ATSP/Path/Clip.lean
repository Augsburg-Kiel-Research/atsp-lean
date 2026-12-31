/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.RegionalBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Opening selected physical wires at two stations

Every uncut wire stays intact. A cut wire has the same fractional
flow on the two ends, but these flows can differ after rounding.
The stations are indexed by arcs in the original path orientation.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network
variable {U E G V : Type*} [Fintype E] [Fintype G] [DecidableEq G]

abbrev Joint (E G : Type*) := E ⊕ E ⊕ G
abbrev Hub (V U G : Type*) := (U ⊕ G × Bool) ⊕ Station V

def orient {I : Type*} (o : Bool) (a : I × I) := if o then a.swap else a

structure Clip (V : Type*) (A : Gates U E G) where
  o : Bool
  cut : E → Bool
  arc : E → Arc V
  cost : E → ℚ
  gate : G → ℚ

namespace Clip
variable {A : Gates U E G} (D : Clip V A)

def ends (e : E) (i : Bool) : Hub V U G :=
  if i then .inl (port false (A.wire e).2) else .inl (port true (A.wire e).1)

def raw : Joint E G → Hub V U G × Hub V U G
  | .inl e => (ends (A := A) e false,
      if D.cut e then .inr (D.arc e,D.o) else ends (A := A) e true)
  | .inr (.inl e) => (.inr (D.arc e,!D.o),ends (A := A) e true)
  | .inr (.inr g) => (.inl (.inr (g,false)),.inl (.inr (g,true)))

def flow : Joint E G → ℚ
  | .inl e => A.amount e
  | .inr (.inl e) => if D.cut e then A.amount e else 0
  | .inr (.inr g) => A.load g

def part : Part (Hub V U G) (Joint E G) where
  edge e := orient D.o (D.raw e)
  mass := D.flow
  cost := Sum.elim D.cost (Sum.elim (fun _ => 0) D.gate)
  fixed := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) A.fixed)
  nn := by
    rintro (e|e|g)
    · exact A.nn _
    · rw [flow]; split <;> first | exact A.nn _ | exact le_rfl
    · exact A.load_nn _
  unit := by
    rintro (e|e|g) h
    · cases h
    · cases h
    · exact A.unit _ h

theorem clip_price :
    (∑ e, D.part.cost e * D.part.mass e) =
      (∑ e, D.cost e * A.amount e) + ∑ g, D.gate g * A.load g := by
  simp only [part,flow,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,
    sum_const_zero,zero_add]

def inserted (p : Hub V U G → ℚ) (e : E) :=
  if D.cut e then A.amount e * (p (.inr (D.arc e,D.o)) - p (.inr (D.arc e,!D.o))) else 0

theorem raw_net (p : Hub V U G → ℚ) :
    net D.raw D.flow p = -(∑ e, D.inserted p e) := by
  have hc := (A.circuit D.cost D.gate).balanced (p ∘ Sum.inl)
  rw [net,Fintype.sum_sum_type] at hc
  change (∑ i, A.amount i * (p (ends (A := A) i false) - p (ends (A := A) i true))) +
    (∑ g, A.load g * (p (.inl (.inr (g,false))) - p (.inl (.inr (g,true))))) = 0 at hc
  rw [net,Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc,← sum_add_distrib]
  have hw (i : E) :
      D.flow (.inl i) * (p (D.raw (.inl i)).1 - p (D.raw (.inl i)).2) +
      D.flow (.inr (.inl i)) * (p (D.raw (.inr (.inl i))).1 - p (D.raw (.inr (.inl i))).2) =
      A.amount i * (p (ends (A := A) i false) - p (ends (A := A) i true)) - D.inserted p i := by
    simp only [flow,raw,inserted]
    split <;> ring
  simp only [hw,sum_sub_distrib]
  simp only [flow,raw]
  linarith only [hc]

theorem part_net (p : Hub V U G → ℚ) :
    net D.part.edge D.part.mass p = -∑ e, if D.cut e then
      A.amount e * (p (.inr (D.arc e,false)) - p (.inr (D.arc e,true))) else 0 := by
  have he := D.raw_net p
  cases ho : D.o
  · simpa only [part,orient,ho,Bool.false_eq_true,ite_false,Bool.not_false,inserted] using he
  · have eq : net D.part.edge D.part.mass p = -net D.raw D.flow p := by
      rw [net,net,← sum_neg_distrib]
      exact sum_congr rfl fun e _ => by simp [part,orient,ho,← mul_neg]
    rw [eq,he]
    refine congrArg Neg.neg ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [inserted,ho,Bool.not_true]
    split <;> ring

def left (z : Joint E G → ℚ) (e : E) := z (.inl e)
def right (z : Joint E G → ℚ) (e : E) :=
  if D.cut e then z (.inr (.inl e)) else z (.inl e)
def gateFlow (z : Joint E G → ℚ) (g : G) := z (.inr (.inr g))

def Free (D : Clip V A) (z : Joint E G → ℚ) : Prop :=
  D.part.Bounds z ∧ ∀ p : Hub V U G → ℚ, (∀ a, p (.inr a) = 0) → net D.part.edge z p = 0

variable {D} {z : Joint E G → ℚ}

theorem projected (h : D.Free z) (p : U ⊕ G × Bool → ℚ) :
    (∑ e, left z e * p (port true (A.wire e).1)) -
    (∑ e, D.right z e * p (port false (A.wire e).2)) +
    (∑ g, gateFlow z g * (p (.inr (g,false)) - p (.inr (g,true)))) = 0 := by
  let w : Hub V U G → ℚ := Sum.elim p (fun _ => 0)
  have hc : net D.raw z w = 0 := by
    have hh := h.2 w (fun _ => rfl)
    cases ho : D.o
    · simpa only [part,orient,ho,Bool.false_eq_true,ite_false] using hh
    · have eq : net D.part.edge z w = -net D.raw z w := by
        rw [net,net,← sum_neg_distrib]
        exact sum_congr rfl fun e _ => by simp [part,orient,ho,← mul_neg]
      exact neg_eq_zero.mp (eq.symm.trans hh)
  rw [net,Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc,← sum_add_distrib] at hc
  rw [← sum_sub_distrib]
  refine Eq.trans (congrArg (· + _) (sum_congr rfl fun e _ => ?_)) hc
  by_cases he : D.cut e
  · simp [left,right,he,w,raw,ends,sub_eq_add_neg]
  have hz : z (.inr (.inl e)) = 0 := by
    by_contra hn
    have hh := h.1.2.2.1 _ hn
    simp [part,flow,he] at hh
  simp [left,right,he,w,raw,ends,hz,mul_sub]

end Clip
end ATSP.Path.Rooted
