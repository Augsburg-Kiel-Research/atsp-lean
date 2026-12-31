/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Selection
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The stopping rule

For each step take the earliest low ancestor in the same region.
A stopped step still receives a compulsory gate. Its two optional gates
carry zero, and its incoming selection avoids the original reservation.
-/

@[expose] public section
namespace ATSP.Deletion
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}

structure Control (f : Fin n → Node x Y) (S : Finset V) where
  schedule : Schedule x Y S f
  nonempty : S.Nonempty
  feasible : TourFeasible x
  W : Fin n → Finset V
  owner : ∀ i, Owner Y (f i).prior (f i).zone (W i)
  φ : Finset V → Amount V
  split : ∀ W, Rank.Split (level W) (ActiveSet f W) x (φ W)

namespace Control
variable (F : Control f S) {i j : Fin n}

def lower (i : Fin n) := F.φ (F.W i)
def d (i : Fin n) := incoming (F.lower i) (f i).zone
def e (i : Fin n) := outgoing (F.lower i) (f i).zone

include F in
theorem proper (i : Fin n) : (f i).zone ≠ univ := by
  obtain ⟨v,hv⟩ := F.nonempty
  exact fun he => disjoint_left.mp (f i).block.disjoint (he.symm ▸ mem_univ v)
    (F.schedule.subset i hv)

theorem mass (i : Fin n) : 0 ≤ F.d i ∧ F.d i ≤ F.e i := by
  have sp := F.split (F.W i)
  exact ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => sp.nonneg _,
    sp.input_le_exit (active_subset (F.owner i))⟩

def Above (i j : Fin n) : Prop :=
  i < j ∧ F.W i = F.W j ∧ (f j).zone ⊆ (f i).zone

def Active (j : Fin n) : Prop := ∀ i, F.Above i j → 1/2 ≤ F.e i

def Low (i : Fin n) := F.Active i ∧ F.e i < 1/2

theorem trans {k : Fin n} (h : F.Above i j) (h' : F.Above j k) : F.Above i k :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h'.2.2.trans h.2.2⟩

theorem exclusive (h : F.Above i j) (hl : F.Low i) : ¬ F.Active j :=
  fun hj => hl.2.not_ge (hj _ h)

theorem earlier (h : ¬ F.Active j) : ∃ i, F.Above i j ∧ F.Low i := by
  classical
  unfold Active at h
  push Not at h
  obtain ⟨i,hi,hlt⟩ := h
  obtain ⟨k,hk,hmin⟩ := exists_min_image
    (univ.filter fun k => F.Above k j ∧ F.e k < 1/2) Fin.val
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hlt⟩⟩
  obtain ⟨ha,hb⟩ := (mem_filter.mp hk).2
  refine ⟨k,ha,fun p hp => ?_,hb⟩
  by_contra! h
  exact hp.1.not_ge (hmin p (mem_filter.mpr ⟨mem_univ _,F.trans hp ha,h⟩))

theorem comparable {k : Fin n} (hi : F.Above i k) (hj : F.Above j k) (hij : i < j) :
    F.Above i j := by
  obtain ⟨v,hv⟩ := (f k).block.inhabited
  exact ⟨hij,hi.2.1.trans hj.2.1.symm,(f i).block.later (f j).block.toCell
    ((f i).progress.1.trans (F.schedule.order hij))
    (not_disjoint_iff.mpr ⟨v,hi.2.2 hv,hj.2.2 hv⟩)⟩

theorem unique {k : Fin n} (hi : F.Above i k) (hj : F.Above j k)
    (hl : F.Low i) (hl' : F.Low j) : i = j := by
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (F.exclusive (F.comparable hi hj ht) hl hl'.1).elim
  · exact ht
  · exact (F.exclusive (F.comparable hj hi ht) hl' hl.1).elim

open scoped Classical
noncomputable def paidInput (i : Fin n) := if F.Active i then F.d i else 0

def Rules (i : Fin n) (p : Allocation x (f i).zone (F.paidInput i) (F.e i)) : Prop :=
  (F.Active i → 1/2 ≤ F.e i → (∀ a, p.leave a ≤ F.lower i a) ∧
    p.enter = 0 ∧ p.takeIn = 0 ∧ p.takeOut = 0) ∧
  (F.Low i → p.leave = 0 ∧ p.takeIn = into (F.lower i) (f i).zone ∧
    (∀ a, p.takeOut a ≤ away (F.lower i) (f i).zone a) ∧
    ∀ a, p.takeOut a = F.d i * away (F.lower i) (f i).zone a / F.e i) ∧
  (∀ j, F.Above j i → F.Low j → p.leave = 0 ∧ p.takeIn = 0 ∧ p.takeOut = 0 ∧
    ∀ a, p.enter a + into (F.lower j) (f j).zone a ≤ x a)

theorem allocation (i : Fin n) : ∃ p, F.Rules i p := by
  have sp := F.split (F.W i)
  have ht := (f i).block.inhabited
  have mass := F.mass i
  by_cases ha : F.Active i
  · have eq : F.paidInput i = F.d i := ite_eq_left ha
    rcases le_or_gt (1/2) (F.e i) with he|he
    · obtain ⟨p,hp⟩ := high sp.nonneg sp.le (eq.trans_ge mass.1) (eq.trans_le mass.2) he
      exact ⟨p,fun _ _ => hp,fun h => (h.2.not_ge he).elim,
        fun _ h hl => (F.exclusive h hl ha).elim⟩
    · obtain ⟨p,hp⟩ := low F.feasible sp.nonneg sp.le ht (F.proper i) mass.2 he
      let q : Allocation x (f i).zone (F.paidInput i) (F.e i) := eq.symm ▸ p
      refine ⟨q,fun _ h => (he.not_ge h).elim,fun _ => ?_,
        fun _ h hl => (F.exclusive h hl ha).elim⟩
      unfold q
      generalize F.paidInput i = d at eq ⊢
      subst d
      exact hp
  · obtain ⟨j,hj,hl⟩ := F.earlier ha
    have sp' := F.split (F.W j)
    obtain ⟨p,hp⟩ := stopped F.feasible sp'.nonneg sp'.le ht (F.proper i)
      ((F.mass j).2.trans hl.2.le) (mass.1.trans mass.2)
    have eq : F.paidInput i = 0 := ite_eq_right ha
    let q : Allocation x (f i).zone (F.paidInput i) (F.e i) := eq.symm ▸ p
    refine ⟨q,fun h => (ha h).elim,fun h => (ha h.1).elim,?_⟩
    intro k hk hk'
    have ke := F.unique hk hj hk' hl
    subst k
    unfold q
    generalize F.paidInput i = d at eq ⊢
    subst d
    exact hp

end Control
end ATSP.Deletion
