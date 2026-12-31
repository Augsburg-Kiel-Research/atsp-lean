/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Strip
public import ATSP.Local.Plan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Pairing the two gate choices on a selected port -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [Fintype V] {x : Amount V} {e : V × V} {C : Finset ℚ}
    {τ : ℚ} {cap : Local.Port V → ℚ} {q : Local.Port V}

def tapValue {G : Type*} (o : Bool) (f : G → ℚ) (a : Action G) :=
  a.elim 0 fun p => f (if o then p.2 else p.1)

def side (p : Local.Plan cap τ) (o : Bool) := if o then p.depart else p.arrive

structure Pairing (p : Local.Plan cap τ) (q : Local.Port V) (b : ℚ) where
  enter : Strip.{u,u} univ (p.arrive q) b
  leave : Strip.{u,u} univ (p.depart q) b

def paired (p : Local.Plan cap τ) (q : Local.Port V) (b : ℚ) : Pairing p q b :=
  ⟨Classical.choice (strip_exists _ _ (p.arrive_nn q) _),
   Classical.choice (strip_exists _ _ (p.depart_nn q) _)⟩

namespace Pairing
variable {p : Local.Plan cap τ} {b : ℚ} (a : Pairing p q b)

def points := insert b (a.enter.cuts ∪ a.leave.cuts)

theorem size : a.points.card ≤ 2 * Fintype.card (Local.G V) + 1 := by
  rw [two_mul]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add (a.enter.size.trans card_univ.le) (a.leave.size.trans card_univ.le))) _)

def act (t : ℚ) : Action (Local.G V) :=
  (a.enter.select t).bind fun g => (a.leave.select t).map fun h => (g,h)

theorem select (t : ℚ) :
    a.act t ≠ none ↔ b < t ∧ t ≤ b + p.selected q := by
  have he := a.enter.range t
  have hl := a.leave.range t
  rw [← p.ports q] at hl
  change _ ↔ b < t ∧ t ≤ b + ∑ g, p.arrive q g
  unfold act
  cases h : a.enter.select t <;> cases h' : a.leave.select t <;> simp [h,h'] at he hl ⊢ <;> tauto

theorem used {t : ℚ} {g h : Local.G V} (he : a.act t = some (g,h)) :
    0 < p.arrive q g ∧ 0 < p.depart q h ∧ b < t ∧ t ≤ b + p.selected q := by
  refine ⟨?_,?_,(a.select t).mp (he.trans_ne (by simp))⟩
  all_goals
    unfold act at he
    cases hm : a.enter.select t <;> cases hn : a.leave.select t <;> simp [hm,hn] at he
    obtain ⟨rfl,rfl⟩ := he
    first | exact a.enter.used _ _ hm | exact a.leave.used _ _ hn

theorem value (o : Bool) (f : Local.G V → ℚ) (t : ℚ) :
    tapValue o f (a.act t) = atGate f (if o then a.leave.select t else a.enter.select t) := by
  have he := a.enter.range t
  have hl := a.leave.range t
  rw [← p.ports q] at hl
  have both := he.trans hl.symm
  unfold act
  cases h : a.enter.select t <;> cases h' : a.leave.select t <;> simp [h,h'] at both
  all_goals cases o <;> rfl

theorem recover (hc : 0 ∈ C) (ha : a.points ⊆ C)
    (hn : 0 ≤ b) (hx : b + p.selected q ≤ x e) (o : Bool) (f : Local.G V → ℚ) :
    (∑ i : C, portion C x (e,i) * tapValue o f (a.act i)) = ∑ g, side p o q g * f g := by
  obtain ⟨hb,hs⟩ := insert_subset_iff.mp ha
  have h := union_subset_iff.mp hs
  simp only [a.value]
  cases o
  · exact a.enter.recover hc hb h.1 hn hx f
  · exact a.leave.recover hc hb h.2 hn (by rw [← p.ports q]; exact hx) f

end Pairing

end ATSP.Scaled
