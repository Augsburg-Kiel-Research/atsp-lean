/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Capacity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Compiling two free gates and fixed transitions into local selections -/

@[expose] public section
namespace ATSP.Local
open Finset

structure Frame (V : Type*) where
  enter : Port V → ℚ
  leave : Port V → ℚ
  outside : Port V → ℚ
  restore : Port V → ℚ
  pairs : Port V → Port V → ℚ

namespace Frame
variable {V : Type*} [DecidableEq V] [Fintype V] {cap : Port V → ℚ} {τ : ℚ} (w : Frame V)

def arrive (p : Port V) : G V → ℚ
  | .inl none => w.enter p
  | .inl (some true) => w.outside p
  | .inl (some false) => 0
  | .inr (q,r) => if p = q then w.pairs q r else 0

def depart (p : Port V) : G V → ℚ
  | .inl none => w.leave p
  | .inl (some true) => w.restore p
  | .inl (some false) => 0
  | .inr (q,r) => if p = r then w.pairs q r else 0

def head (p : Port V) := w.enter p + w.outside p + ∑ q, w.pairs p q
def tail (p : Port V) := w.leave p + w.restore p + ∑ q, w.pairs q p

structure Fits (cap : Port V → ℚ) (τ : ℚ) : Prop where
  nonneg : ∀ p, 0 ≤ w.enter p ∧ 0 ≤ w.leave p ∧ 0 ≤ w.outside p ∧ 0 ≤ w.restore p
  nn : ∀ p q, 0 ≤ w.pairs p q
  upper : ∀ p q, w.pairs p q ≤ τ
  space : ∀ p, w.head p ≤ cap p
  balanced : ∀ p, w.head p = w.tail p
  in_total : ∑ p, w.enter p = τ
  out_total : ∑ p, w.leave p = τ
  move : ∑ p, w.outside p = ∑ p, w.restore p
  limit : ∑ p, w.outside p ≤ τ

theorem arrive_eq (p : Port V) : ∑ g, w.arrive p g = w.head p := by
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
    arrive,head]

theorem depart_eq (p : Port V) : ∑ g, w.depart p g = w.tail p := by
  simp [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_option,
    depart,tail]

theorem first (p q : Port V) : ∑ a, w.arrive a (.inr (p,q)) = w.pairs p q := by
  simp only [arrive,sum_ite_eq',mem_univ,ite_true]

theorem second (p q : Port V) : ∑ a, w.depart a (.inr (p,q)) = w.pairs p q := by
  simp only [depart,sum_ite_eq',mem_univ,ite_true]

def compile (h : w.Fits cap τ) : Plan cap τ where
  arrive := w.arrive
  depart := w.depart
  arrive_nn := by
    rintro p (_|⟨q,r⟩)
    · rename_i b
      rcases b with _|(_|_)
      · exact (h.nonneg p).1
      · exact le_rfl
      · exact (h.nonneg p).2.2.1
    · exact ite_nonneg (h.nn q r) le_rfl
  depart_nn := by
    rintro p (_|⟨q,r⟩)
    · rename_i b
      rcases b with _|(_|_)
      · exact (h.nonneg p).2.1
      · exact le_rfl
      · exact (h.nonneg p).2.2.2
    · exact ite_nonneg (h.nn q r) le_rfl
  space p := (w.arrive_eq p).trans_le (h.space p)
  ports p := (w.arrive_eq p).trans ((h.balanced p).trans (w.depart_eq p).symm)
  gates := by
    rintro (b|⟨q,r⟩)
    · rcases b with _|(_|_)
      · exact h.in_total.trans h.out_total.symm
      · rfl
      · exact h.move
    · exact (w.first q r).trans (w.second q r).symm
  limit := by
    rintro (b|⟨q,r⟩)
    · rcases b with _|(_|_)
      · exact h.in_total.le
      · simp only [arrive,sum_const_zero]
        exact (sum_nonneg fun p _ => (h.nonneg p).1).trans_eq h.in_total
      · exact h.limit
    · exact (w.first q r).trans_le (h.upper q r)
  compulsory := h.in_total
  fixed_in p q r hp := by
    by_contra hn
    simp [arrive,hn] at hp
  fixed_out p q r hp := by
    by_contra hn
    simp [depart,hn] at hp
  unused _ := ⟨rfl,rfl⟩

theorem low (h : w.Fits cap τ)
    (all : ∀ a, w.head (true,true,a) = cap (true,true,a))
    (off : ∀ a, w.enter (true,true,a) = 0)
    (start : ∀ q, 0 < w.outside q → q.1 = true ∧ q.2.1 = true)
    (stop : ∀ q, 0 < w.restore q → q.1 = false ∧ q.2.1 = true)
    (pair : ∀ a q, 0 < w.pairs (true,true,a) q → q.1 = false ∧ q.2.1 = true) :
    (w.compile h).Low := by
  refine ⟨fun a => (w.arrive_eq _).trans (all a),?_,?_,?_⟩
  · rintro a (b|⟨q,r⟩) hp
    · rcases b with _|(_|_)
      · exact False.elim ((off a).not_gt hp)
      · exact False.elim (lt_irrefl _ hp)
      · rfl
    · rw [← (w.compile h).fixed_in _ _ _ hp]
      exact ⟨rfl,rfl⟩
  · rintro p (b|⟨q,r⟩) he hp
    · obtain rfl : b = some true := he
      exact start p hp
    · exact (w.compile h).fixed_in _ _ _ hp |>.symm ▸ (show q.1 = true ∧ q.2.1 = true from he)
  · rintro p (b|⟨⟨c,d,a⟩,r⟩) he hp
    · obtain rfl : b = some true := he
      exact stop p hp
    · obtain ⟨rfl,rfl⟩ : c = true ∧ d = true := he
      obtain rfl := (w.compile h).fixed_out _ _ _ hp
      apply pair a
      change 0 < w.depart _ _ at hp
      simp only [depart,ite_true] at hp
      exact hp

end Frame
end ATSP.Local
