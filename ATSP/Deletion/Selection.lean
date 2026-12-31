/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Allocation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Choosing the labels at a high node, a low node and its descendants

Selections are fractions of individual original arcs. The last part of
an incoming label is always used at a stopped node. Thus reserved initial
portions cannot supply a compulsory witness further down. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Prices
variable {V : Type*} [Fintype V] [DecidableEq V] {T W : Finset V}
    {x φ : Amount V} {d e : ℚ}

def into (x : Amount V) (T : Finset V) (a : V × V) : ℚ :=
  if a.2 ∈ T ∧ a.1 ∉ T then x a else 0

def away (x : Amount V) (T : Finset V) (a : V × V) : ℚ :=
  if a.1 ∈ T ∧ a.2 ∉ T then x a else 0

theorem into_sum (x : Amount V) (T : Finset V) : ∑ a, into x T a = incoming x T := by
  rw [← incoming_eq]
  simp [into,enters,mul_ite]

theorem away_sum (x : Amount V) (T : Finset V) : ∑ a, away x T a = outgoing x T := by
  conv => rhs; rw [← Finset.sdiff_sdiff_eq_self (subset_univ T), outgoing_compl,← incoming_eq]
  simp [away,enters,mul_ite,and_comm]

omit [Fintype V] in
theorem into_bound (h : ∀ a, 0 ≤ φ a) (a : V × V) : 0 ≤ into φ T a ∧ into φ T a ≤ φ a := by
  unfold into
  split <;> simp [h]

omit [Fintype V] in
theorem away_bound (h : ∀ a, 0 ≤ φ a) (a : V × V) : 0 ≤ away φ T a ∧ away φ T a ≤ φ a := by
  unfold away
  split <;> simp [h]

omit [Fintype V] in
theorem into_pos {a : V × V} (h : 0 < into φ T a) : a.2 ∈ T ∧ a.1 ∉ T := by
  by_contra hn
  simp [into,hn] at h

omit [Fintype V] in
theorem away_pos {a : V × V} (h : 0 < away φ T a) : a.1 ∈ T ∧ a.2 ∉ T := by
  by_contra hn
  simp [away,hn] at h

omit [DecidableEq V] in
/-- Proportional filling, including the zero-demand, zero-supply case. -/
theorem fill (x : Amount V) (hx : ∀ a, 0 ≤ x a) (hd : 0 ≤ d) (hu : d ≤ ∑ a, x a) :
    ∃ y : Amount V, (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧ (∑ a, y a) = d ∧
      ∀ a, y a = d * x a / (∑ i, x i) := by
  rcases hd.eq_or_lt with rfl|hp
  · exact ⟨0,fun a => ⟨le_rfl,hx a⟩,by simp,by simp⟩
  have pos := hp.trans_le hu
  refine ⟨fun a => d * x a / (∑ i, x i),fun a => ⟨div_nonneg
    (mul_nonneg hp.le (hx a)) pos.le,?_⟩,?_,fun a => rfl⟩
  · rw [div_le_iff₀ pos,mul_comm d]
    exact mul_le_mul_of_nonneg_left hu (hx a)
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_sum]
    rw [mul_assoc, mul_inv_cancel₀ pos.ne',mul_one]

theorem high (hn : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (hd : 0 ≤ d) (hb : d ≤ outgoing φ T) (he : 1/2 ≤ outgoing φ T) :
    ∃ p : Allocation x T d (outgoing φ T), (∀ a, p.leave a ≤ φ a) ∧
      p.enter = 0 ∧ p.takeIn = 0 ∧ p.takeOut = 0 := by
  obtain ⟨y,h,hy,_⟩ := fill (away φ T) (fun a => (away_bound hn _).1)
    (show (0:ℚ) ≤ 1/2 by norm_num) ((away_sum φ T).symm ▸ he)
  have nx (a) := (hn a).trans (hu a)
  have small (a) := (h a).2.trans (away_bound hn _).2
  let p : Allocation x T d (outgoing φ T) :=
    { enter := 0, leave := y, takeIn := 0, takeOut := 0, low := ⟨hd,hb⟩
      spaceIn := fun a => by simp [nx]
      spaceOut := fun a => by simpa using And.intro (h a).1 ((small a).trans (hu a))
      separate := fun a => .inr rfl
      heads := by simp
      tails := fun a ha => away_pos ((show 0 < y a by simpa using ha).trans_le (h a).2)
      compulsory := by simp [hy]
      outside := by rw [ite_eq_right (not_lt.mpr he)]; simp
      privateReturn := by rw [ite_eq_right (not_lt.mpr he)]; simp }
  exact ⟨p,small,rfl,rfl,rfl⟩

end ATSP.Deletion

namespace ATSP.Deletion
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {T W : Finset V}
    {x φ : Amount V} {d e : ℚ}

/-- All internal incoming arcs are available at a descendant. For an
external label only the lower input of W has been reserved. -/
theorem eligible (hx : TourFeasible x) (hn : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (ht : T.Nonempty) (hp : T ≠ univ) (hl : incoming φ W ≤ 1/2) :
    ∃ y : Amount V, (∀ a, 0 ≤ y a ∧ y a + into φ W a ≤ x a) ∧
      (∀ a, 0 < y a → a.2 ∈ T ∧ a.1 ∉ T) ∧ ∑ a, y a = 1/2 := by
  let z : Amount V := fun a => x a - into φ W a
  have hz (a) : 0 ≤ z a := sub_nonneg.mpr ((into_bound hn _).2.trans (hu a))
  have cap : 1/2 ≤ ∑ a, into z T a := by
    have le : ∑ a, into x T a ≤ ∑ a, into z T a + ∑ a, into φ W a := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      simp only [into,z]
      split_ifs <;> first | linarith [hn a]
    rw [into_sum x,into_sum φ] at le
    linarith [hx.cut T ht hp]
  obtain ⟨y,h,hy,_⟩ := fill (into z T) (fun a => (into_bound hz _).1) (by norm_num) cap
  refine ⟨y,fun a => ⟨(h a).1,?_⟩,fun a ha => into_pos (ha.trans_le (h a).2),hy⟩
  exact le_sub_iff_add_le.mp ((h a).2.trans (into_bound hz _).2)

theorem low (hx : TourFeasible x) (hn : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (ht : T.Nonempty) (hp : T ≠ univ)
    (hb : incoming φ T ≤ outgoing φ T) (he : outgoing φ T < 1/2) :
    ∃ p : Allocation x T (incoming φ T) (outgoing φ T), p.leave = 0 ∧ p.takeIn = into φ T ∧
      (∀ a, p.takeOut a ≤ away φ T a) ∧
      (∀ a, p.takeOut a = incoming φ T * away φ T a / outgoing φ T) := by
  have hd : 0 ≤ incoming φ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _
  obtain ⟨y,hy,heads,mass⟩ := eligible hx hn hu ht hp (hb.trans he.le)
  obtain ⟨z,hz,sumz,eq⟩ := fill (away φ T) (fun a => (away_bound hn _).1)
    hd (hb.trans_eq (away_sum φ T).symm)
  let p : Allocation x T (incoming φ T) (outgoing φ T) :=
    { enter := y, leave := 0, takeIn := into φ T, takeOut := z, low := ⟨hd,hb⟩
      spaceIn := fun a => ⟨(hy a).1,(into_bound hn _).1,(hy a).2⟩
      spaceOut := fun a => ⟨le_rfl,(hz a).1,(zero_add _).trans_le
        (((hz a).2.trans (away_bound hn a).2).trans (hu a))⟩
      separate := fun _ => .inl rfl
      heads := by
        intro a ha
        rcases lt_or_ge 0 (y a) with h|h
        · exact heads _ h
        · exact into_pos (show 0 < into φ T a by linarith)
      tails := fun a ha => away_pos ((show 0 < z a by simpa using ha).trans_le (hz a).2)
      compulsory := by simp [mass]
      outside := by rw [ite_eq_left he,into_sum]
      privateReturn := by rw [ite_eq_left he,sumz] }
  refine ⟨p,rfl,rfl,fun a => (hz a).2,fun a => ?_⟩
  change z a = _
  rw [← away_sum]
  exact eq a

theorem stopped (hx : TourFeasible x) (hn : ∀ a, 0 ≤ φ a) (hu : ∀ a, φ a ≤ x a)
    (ht : T.Nonempty) (hp : T ≠ univ) (hl : incoming φ W ≤ 1/2)
    (he : 0 ≤ e) : ∃ p : Allocation x T 0 e, p.leave = 0 ∧ p.takeIn = 0 ∧
      p.takeOut = 0 ∧ ∀ a, p.enter a + into φ W a ≤ x a := by
  obtain ⟨y,hy,heads,mass⟩ := eligible hx hn hu ht hp hl
  let p : Allocation x T 0 e :=
    { enter := y, leave := 0, takeIn := 0, takeOut := 0, low := ⟨le_rfl,he⟩
      spaceIn := fun a => ⟨(hy a).1,le_rfl,(add_le_add_right (into_bound hn a).1 _).trans (hy a).2⟩
      spaceOut := fun a => by simp [hx.nonneg]
      separate := fun _ => .inl rfl
      heads := fun a ha => heads a (by simpa using ha)
      tails := by simp
      compulsory := by simp [mass]
      outside := by simp
      privateReturn := by simp }
  exact ⟨p,rfl,rfl,rfl,fun a => (hy a).2⟩

end ATSP.Deletion
