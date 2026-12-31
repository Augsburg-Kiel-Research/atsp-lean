/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Weights
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The half-price convention, joins of paths, and estimate (17) -/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Network Prices Certificate.Tour

variable {V : Type*} [DecidableEq V] {T R : Finset V} {v i s : V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {H L : View V} {l : List V}

def tariff (Y : A → ℚ) (u v : V) : ℚ :=
  ∑ R : A, Y R * (enters R.val (u,v) + enters R.val (v,u)) / 2

def fare (Y : A → ℚ) (s : V) (l : List V) := Network.charge (tariff Y) s l

def united (L H : View V) : View V := fun R => L R + H R - L R * H R

def joined (Y : A → ℚ) (L H : View V) (u w : ℚ) := B * weighted Y (united L H) - (u+w)

def goalPrice (Y : A → ℚ) (v : V) (H : View V) (a ξ : ℚ) :=
  (K*(weighted Y H - weighted Y (central v)/2 - a) - ξ)/B

theorem tariff_symm (Y : A → ℚ) (s i : V) : tariff Y s i = tariff Y i s := by
  apply sum_congr rfl
  intro R _
  rw [add_comm]

theorem fare_entries (Y : A → ℚ) (p : Route x T s v l) :
    fare Y s l + weighted Y (central v)/2 - weighted Y (central s)/2 =
      weighted Y (fun R => entries R s l) := by
  induction l generalizing s with
  | nil =>
    have e : s = v := p.walk.2
    simp [fare,Network.charge,e,weighted,entries]
  | cons i l ih =>
    have eq : tariff Y s i + weighted Y (central i)/2 - weighted Y (central s)/2 =
        weighted Y (fun R => enters R (s,i)) := by
      unfold weighted tariff
      rw [div_eq_mul_inv (∑ R : A, Y R * central i R.val),
        div_eq_mul_inv (∑ R : A, Y R * central s R.val),sum_mul,sum_mul,← sum_add_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl fun R _ => ?_
      by_cases hs : s ∈ R.val <;> by_cases hi : i ∈ R.val <;>
        simp [central,enters,hs,hi] <;> ring
    have rhs : weighted Y (fun R => entries R s (i :: l)) =
        weighted Y (fun R => enters R (s,i)) + weighted Y (fun R => entries R i l) := by
      simp only [weighted,entries_cons,mul_add,sum_add_distrib]
    rw [rhs,←eq,← ih p.tail,fare,Network.charge,fare]
    ring

theorem Legal.price_eq (p : Legal x T v A s l) (Y : A → ℚ) :
    weighted Y (see s l) = fare Y s l + weighted Y (central v)/2 + weighted Y (central s)/2 := by
  have he : weighted Y (see s l) = weighted Y (central s) +
      weighted Y (fun R => entries R s l) := by
    unfold weighted
    rw [← sum_add_distrib]
    refine sum_congr rfl fun R _ => ?_
    rw [see,hit_eq (p.once _ R.property),mul_add]
    rfl
  rw [he,← fare_entries Y p.route]
  ring

theorem Legal.price (p : Legal x T v A s l) (hy : ∀ R, 0 ≤ Y R) :
    fare Y s l ≤ weighted Y (see s l) - weighted Y (central v)/2 := by
  have nn : 0 ≤ weighted Y (central s) := sum_nonneg fun R _ =>
    mul_nonneg (hy _) (by unfold central; split <;> simp)
  rw [p.price_eq Y]
  linarith

theorem united_eq (hl : Covers v A L) (hh : Covers v A H) (Y : A → ℚ) :
    weighted Y (united L H) = weighted Y L + weighted Y H - weighted Y (central v) -
      common Y v H L := by
  unfold weighted common
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun R _ => ?_
  by_cases hv : v ∈ R.val
  · simp [united,hl _ R.property hv,hh _ R.property hv,central,hv]
  · simp [united,central,hv]
    ring

/-- Failed concatenation with a partner of price w implies (17). -/
theorem shared_lower (hl : Covers v A L) (hh : Covers v A H) {u w a ξ D : ℚ}
    (hu : u ≤ weighted Y L - weighted Y (central v)/2)
    (hw : w ≤ weighted Y H - weighted Y (central v)/2)
    (hd : 1 - a - D ≤ u) (fail : joined Y L H u w ≤ K + ξ) :
    goalPrice Y v H a ξ - K/B*D ≤ common Y v H L := by
  rw [joined,united_eq hl hh] at fail
  unfold goalPrice
  unfold B K at *
  linarith only [fail,hu,hw,hd]

theorem common_lower {H : View V} (hh : Covers v A H) (hy : ∀ R, 0 ≤ Y R)
    (hn : ∀ R, 0 ≤ H R) (h : Shores x T A) (he : ∀ R ∈ A, R.Nonempty)
    {w a ξ : ℚ} {D : V → ℚ} (d : Dist x T v A (imageWeight Y H))
    (hw : w ≤ weighted Y H - weighted Y (central v)/2)
    (hd : ∀ s l, Legal x T v A s l → 1 - a - D s ≤ fare Y s l)
    (fail : ∀ s ∈ T, ∃ l, Legal x T v A s l ∧ cost (v := v) (imageWeight Y H) s l = d.d s ∧
      joined Y (see s l) H (fare Y s l) w ≤ K + ξ) (s : V) (hs : s ∈ T) :
    goalPrice Y v H a ξ - K/B*D s ≤ d.d s := by
  obtain ⟨l,p,eq,hf⟩ := fail s hs
  have low := shared_lower (see_covers p.route A) hh (p.price hy) hw (hd s l p) hf
  exact low.trans ((common_le h he hy hn v s l).trans_eq eq)

end ATSP.Local
