/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Rates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The portions excluded at stopped descendants

The side used by a descendant depends on which private return was
constructed. On this side every optional transition uses a lower
reservation. Its mass is exactly d.
-/

@[expose] public section
namespace ATSP.Local
open Finset Scale.Ports

variable {V : Type*} [Fintype V] {cap : Port V → ℚ} {τ d : ℚ}

structure Reservation (p : Plan cap τ) (b : Bool) (d : ℚ) : Prop extends p.Low where
  boundary : (∀ q, 0 < p.arrive q (.inl none) → q.1 = true) ∨
    (∀ q, 0 < p.depart q (.inl none) → q.1 = false)
  mass : ∑ a, p.selected (b,true,a) = d
  enter : ∀ a g, 0 < p.arrive (b,false,a) g → g = .inl none
  leave : ∀ a g, 0 < p.depart (b,false,a) g → g = .inl none

namespace Stock
variable {s : Stock cap τ d} {k : Form} (J : Joint s k) (move : Bool)

def headsFirst (k : Form) := decide (k ≠ .first)

def Compatible (s : Stock cap τ d) (k : Form) : Prop :=
  k ≠ .plain → ∀ q, q.1 = headsFirst k → s.Z q = 0

def Aligned (s : Stock cap τ d) (k : Form) : Prop :=
  (k ≠ .second ∧ ∀ q, 0 < s.Z q → q.1 = true) ∨
  (k ≠ .first ∧ ∀ q, 0 < s.Z q → q.1 = false)

theorem private_zero (s : Stock cap τ d) (k : Form) (compatible : s.Compatible k)
    (a : V × V) :
    let q : Port V := (headsFirst k,false,a)
    s.R k q = 0 ∧ s.L k q = 0 ∧ s.H q = 0 ∧ s.T q = 0 := by
  let q : Port V := (headsFirst k,false,a)
  have he : s.H q = 0 := (s.heads.nn q).eq_or_lt.elim Eq.symm fun h =>
    False.elim (Bool.noConfusion (show false = true from (s.sideH q h).2))
  have ht : s.T q = 0 := (s.tails.nn q).eq_or_lt.elim Eq.symm fun h =>
    False.elim (Bool.noConfusion (show false = true from (s.sideT q h).2))
  refine ⟨?_,?_,he,ht⟩
  · rw [R]
    split
    next eq => exact compatible (by simp [eq]) _ rfl
    next => exact ht
  · rw [L]
    split
    next eq => exact compatible (by simp [eq]) _ rfl
    next => exact he

variable [DecidableEq V]

theorem Joint.reserve (compat : s.Compatible k) (align : s.Aligned k) : Reservation (J.plan move) (headsFirst k) d := by
  refine ⟨J.low move,?_,?_,?_,?_⟩
  · rcases align with ⟨hk,hz⟩|⟨hk,hz⟩
    · left
      intro q hp
      apply hz
      exact (s.upper.nn q).lt_of_ne (fun he => by
        simp [Joint.plan,Frame.compile,Frame.arrive,Joint.frame,A,hk,← he] at hp)
    · right
      intro q hp
      apply hz
      exact (s.upper.nn q).lt_of_ne (fun he => by
        simp [Joint.plan,Frame.compile,Frame.depart,Joint.frame,B,hk,← he] at hp)
  · simp only [J.selected]
    cases hb : headsFirst k
    · simp only [s.usedT,← mul_sum]
      have he : ∑ a, s.T (false,true,a) = 1 := by
        have eq : embed false true (fun a => s.T (false,true,a)) = s.T := by
          funext q
          rcases q with ⟨b,l,a⟩
          by_cases h : b = false ∧ l = true
          · obtain ⟨rfl,rfl⟩ := h
            simp [embed]
          have hz := (s.tails.nn (b,l,a)).eq_or_lt.resolve_right (fun hp => h (s.sideT _ hp))
          simp only [embed,ite_eq_right h,hz]
        exact (embed_total false true _).symm.trans (eq ▸ s.tails.total)
      rw [he,mul_one]
    · have eq : embed true true (fun a => s.H (true,true,a)) = s.H := by
        funext q
        rcases q with ⟨b,l,a⟩
        by_cases h : b = true ∧ l = true
        · obtain ⟨rfl,rfl⟩ := h
          simp [embed]
        have hz := (s.heads.nn (b,l,a)).eq_or_lt.resolve_right (fun hp => h (s.sideH _ hp))
        simp only [embed,ite_eq_right h,hz]
      simp only [s.usedH,← s.allH,← mul_sum]
      rw [← embed_total true true (fun a => s.H (true,true,a)),eq,s.heads.total,mul_one]
  · intro a g hp
    obtain ⟨hz,_,hh,_⟩ := private_zero s k compat a
    rcases g with b|⟨p,q⟩
    · rcases b with _|(_|_)
      · rfl
      · exact False.elim (lt_irrefl _ hp)
      · simp [Joint.plan,Frame.compile,Frame.arrive,Joint.frame,hh] at hp
    · obtain rfl := (J.plan move).fixed_in _ _ _ hp
      have le := single_le_sum (f := (J.frame move).pairs (headsFirst k,false,a))
        (fun j _ => J.pairs_nn move _ j) (mem_univ q)
      rw [J.rows,hz,hh] at le
      simp only [Joint.plan,Frame.compile,Frame.arrive,ite_true] at hp
      exact False.elim (hp.not_ge (le.trans (by simp)))
  · intro a g hp
    obtain ⟨_,hz,_,ht⟩ := private_zero s k compat a
    rcases g with b|⟨p,q⟩
    · rcases b with _|(_|_)
      · rfl
      · exact False.elim (lt_irrefl _ hp)
      · simp [Joint.plan,Frame.compile,Frame.depart,Joint.frame,ht] at hp
    · obtain rfl := (J.plan move).fixed_out _ _ _ hp
      have le := single_le_sum (f := fun q => (J.frame move).pairs q (headsFirst k,false,a))
        (fun j _ => J.pairs_nn move j _) (mem_univ p)
      rw [J.cols,hz,ht] at le
      simp only [Joint.plan,Frame.compile,Frame.depart,ite_true] at hp
      exact False.elim (hp.not_ge (le.trans (by simp)))

end Stock
end ATSP.Local
