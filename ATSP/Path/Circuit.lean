/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.GateBudget
public import ATSP.Network.Tolls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rounding a labelled network with one closing arc

The closing label has unit flow. Removing it changes divergence at the two
true terminals, even though its endpoints in the network need not be
ordinary vertices. Every other used label is expanded on the LP support.
-/

@[expose] public section
namespace ATSP.Path
open Finset Matrix Network Attachment

variable {V U E : Type*} [Fintype E] {N : Circuit U E} {z : E → ℚ}

theorem round_circuit [Fintype U] (N : Circuit U E) :
    ∃ z, N.Rounding z ∧ N.bill z ≤ N.bill N.mass := by
  let i := Fintype.equivFin E
  let j := Fintype.equivFin U
  have hf := N.balanced.feasible N.range i j
  obtain ⟨a,ha,hcost⟩ := Network.round _ _ _ (N.toll ∘ i.symm) _ hf
  let w (k) : ℚ := a k
  obtain ⟨hc,hr⟩ := ha.pull i j
  have hn (e : E) : ∃ k : ℕ, w (i e) = k := by
    have low : (N.low e : ℚ) ≤ (a (i e) : ℚ) := (hr e).1
    have pos := (N.low_nn e).trans (show N.low e ≤ a (i e) by exact_mod_cast low)
    exact ⟨(a (i e)).toNat,by unfold w; exact_mod_cast (Int.toNat_of_nonneg pos).symm⟩
  refine ⟨w ∘ i,⟨hc,hr,hn⟩,?_⟩
  have h₁ : N.bill (w ∘ i) = (N.toll ∘ i.symm) ⬝ᵥ w :=
    Fintype.sum_equiv i _ _ fun e => by simp
  have h₂ : N.bill N.mass = (N.toll ∘ i.symm) ⬝ᵥ (N.mass ∘ i.symm) :=
    Fintype.sum_equiv i _ _ fun e => by simp
  rw [h₁,h₂]
  exact hcost

variable [DecidableEq V] {x : Amount V} {s t : V} {l : List V}

theorem SupportWalk.visited (h : SupportWalk x s t l) (a : V × V)
    (hp : 0 < visits s l a) : 0 < x a := by
  induction l generalizing s with
  | nil => simp [visits] at hp
  | cons i l ih =>
    by_cases he : a = (s,i)
    · rw [he]; exact h.1.rel
    rw [visits,Pi.add_apply,Pi.single_eq_of_ne he,zero_add] at hp
    exact ih ⟨h.1.tail,h.2⟩ hp

variable [Fintype V] [DecidableEq E] {R : Finset V} {Y : Prices.Shore {s,t} → ℚ}

def omitClosing (z : E → ℚ) (r : E) (e : E) := if e = r then 0 else z e

structure Drawing (N : Circuit U E) (x : Amount V) (Y : Prices.Shore {s,t} → ℚ)
    (seed : R → Finset V) (z : E → ℚ) where
  r : E
  site : U → V
  leg : E → List V
  unit : z r = 1
  tail : site (N.edge r).1 = t
  head : site (N.edge r).2 = s
  walks : ∀ e, e ≠ r → z e ≠ 0 →
    SupportWalk x (site (N.edge e).1) (site (N.edge e).2) (leg e)
  cost : (∑ e, charge (toll Y) (site (N.edge e).1) (leg e) * omitClosing z r e) ≤ N.bill z
  lift : ∀ S : Finset V, (∀ e, e ≠ r → z e ≠ 0 → ∀ u ∈ site (N.edge e).1 :: leg e,
      site (N.edge e).1 ∈ S ↔ u ∈ S) →
    ∀ v : R, Uniform S (seed v) ∧ Attachment.Expansion S (component x v.val) (seed v)

namespace Drawing

variable {seed : R → Finset V} (D : Drawing N x Y seed z)

noncomputable def expanded := N.result (omitClosing z D.r) D.site D.leg

theorem nonzero {e : E} (h : omitClosing z D.r e ≠ 0) : e ≠ D.r ∧ z e ≠ 0 := by
  unfold omitClosing at h
  split at h
  · exact (h rfl).elim
  · next he => exact ⟨he,h⟩

theorem integral (hz : N.Rounding z) : Multiplicities D.expanded := by
  intro a
  have hn (e) : ∃ k : ℕ, omitClosing z D.r e = k := by
    unfold omitClosing
    split
    · exact ⟨0,by simp⟩
    · exact hz.integral _
  choose f hf using hn
  choose g hg using fun e => visits_integral (D.site (N.edge e).1) (D.leg e) a
  exact ⟨∑ e, f e * g e,by simp [expanded,Circuit.result,hf,hg]⟩

theorem boundary (hz : N.Rounding z) : Boundary s t D.expanded := by
  intro i
  let p (u : U) : ℚ := if i = D.site u then 1 else 0
  have he : div D.expanded i =
      ∑ e, omitClosing z D.r e * (p (N.edge e).1 - p (N.edge e).2) := by
    simp only [expanded,Circuit.result,div]
    rw [sum_comm (s := (univ : Finset V)),sum_comm (s := (univ : Finset V)),← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum,← mul_sum,← mul_sub]
    by_cases h : omitClosing z D.r e = 0
    · rw [h,zero_mul,zero_mul]
    obtain ⟨hr,hn⟩ := D.nonzero h
    have hw := (D.walks e hr hn).2
    have hb := visits_boundary (D.site (N.edge e).1) (D.leg e) i
    rw [hw] at hb
    exact congrArg (omitClosing z D.r e * ·) hb
  have hc := hz.conserved p
  unfold net at hc
  rw [he,← sum_erase_add _ _ (mem_univ D.r),omitClosing,ite_eq_left rfl,zero_mul,add_zero]
  rw [← sum_erase_add _ _ (mem_univ D.r),D.unit,one_mul] at hc
  have eq := eq_neg_of_add_eq_zero_left hc
  refine (sum_congr rfl fun e he => congrArg (· * (p (N.edge e).1 - p (N.edge e).2))
    (show omitClosing z D.r e = z e from ite_eq_right (mem_erase.mp he).1)).trans ?_
  rw [eq,neg_sub]
  simp only [p,D.head,D.tail]

theorem support (a : V × V) (hp : 0 < D.expanded a) : 0 < x a := by
  obtain ⟨e,_,h⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨hr,hn⟩ := D.nonzero (left_ne_zero_of_mul (show
    omitClosing z D.r e * visits (D.site (N.edge e).1) (D.leg e) a ≠ 0 from h))
  exact (D.walks e hr hn).visited a
    (((visits_integral _ _).nonneg a).lt_of_ne (Ne.symm (right_ne_zero_of_mul h)))

theorem tolls : price (toll Y) D.expanded ≤ N.bill z := by
  refine le_trans (le_of_eq ?_) D.cost
  rw [price,← Fintype.sum_prod_type' (f := fun i j => toll Y i j * D.expanded (i,j))]
  simp only [expanded,Circuit.result,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← visits_cost,Fintype.sum_prod_type,price,sum_mul]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem joined (hz : N.Rounding z) : Joined x D.expanded s t R seed := by
  refine ⟨D.integral hz,D.boundary hz,D.support,fun S h => D.lift _ ?_⟩
  intro e hr hn
  apply visits_closed
  intro i j hp
  apply h
  have nn (a) : 0 ≤ omitClosing z D.r a := by
    unfold omitClosing
    split
    · exact le_rfl
    · exact hz.nn _
  have he : 0 < omitClosing z D.r e := by
    rw [omitClosing,ite_eq_right hr]; exact (hz.nn _).lt_of_ne (Ne.symm hn)
  exact (mul_pos he hp).trans_le (single_le_sum
    (f := fun a => omitClosing z D.r a * visits (D.site (N.edge a).1) (D.leg a) (i,j))
    (fun a _ => mul_nonneg (nn a) ((visits_integral _ _).nonneg _)) (mem_univ _))

end Drawing

theorem round_path [Fintype U] {seed : R → Finset V}
    (N : Circuit U E) (decode : ∀ z, N.Rounding z → Nonempty (Drawing N x Y seed z)) :
    ∃ y, Joined x y s t R seed ∧ price (toll Y) y ≤ N.bill N.mass := by
  obtain ⟨z,hz,hb⟩ := round_circuit N
  obtain ⟨D⟩ := decode z hz
  exact ⟨_,D.joined hz,D.tolls.trans hb⟩

end ATSP.Path
