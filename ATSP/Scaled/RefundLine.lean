/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Charges
public import ATSP.Network.Compile
public import ATSP.Deletion.Control
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Lifting an internal circulation through the scaled ledger

Allocate the same fraction of each label on an arc to the circulation.
Each allocation bypasses every gate, since both endpoints of the arc belong
to the seed. Consequently no gate or arm charge is removed.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [Fintype V] {n : ℕ} {x u : Amount V} {S : Finset V}

/-- A subcirculation supported on arcs with both endpoints in the seed. -/
structure InternalFlow (x u : Amount V) (S : Finset V) : Prop where
  nonneg : ∀ e, 0 ≤ u e
  le : ∀ e, u e ≤ x e
  balance : ∀ v, div u v = 0
  inside : ∀ e, 0 < u e → e.1 ∈ S ∧ e.2 ∈ S

theorem InternalFlow.reverse (hu : InternalFlow x u S) :
    InternalFlow (Rank.rev x) (Rank.rev u) S where
  nonneg e := hu.nonneg (e.2,e.1)
  le e := hu.le (e.2,e.1)
  balance v := sub_eq_zero.mpr (sub_eq_zero.mp (hu.balance v)).symm
  inside e h := (hu.inside (e.2,e.1) h).symm

theorem InternalFlow.price_le (hu : InternalFlow x u S) (c : DirectedMetric V) :
    price c.cost u ≤ price c.cost x :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hu.le (i,j)) (c.nonneg i j)

variable [DecidableEq V] {B : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ}
    {c : DirectedMetric V} {T : Fin n → Finset V} {σ τ : ℚ}

theorem InternalFlow.toll_price (hu : InternalFlow x u S)
    (sys : Prices.System 0 (Prices.arcCost c) x Y π) :
    price (Path.toll Y) u = price c.cost u := by
  have he (i j : V) :
      Path.toll Y i j * u (i,j) =
        c.cost i j * u (i,j) + u (i,j) * (Path.potential Y π i - Path.potential Y π j) := by
    rcases (hu.nonneg (i,j)).eq_or_lt with hz|hp
    · simp [← hz]
    rw [Path.arc_cost sys (hp.trans_le (hu.le _))]
    ring
  simp only [price,he,sum_add_distrib,mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => u (i,j) * Path.potential Y π j)]
  have he' (i : V) :
      ∑ j, u (i,j) * Path.potential Y π i = ∑ j, u (j,i) * Path.potential Y π i := by
    rw [← sum_mul,← sum_mul,sub_eq_zero.mp (hu.balance i)]
  simp [he']

set_option synthInstance.maxSize 512
namespace Ledger
variable (D : Ledger x T σ τ)

/-- Keep the wiring, replacing just the amount on a label. -/
def refundLine (u : Amount V) : Line V D.Label (Key V n) (n+n) :=
  { D.line with amount := fun a => D.line.amount a * (u a.1 / x a.1) }

def refund (u : Amount V) : D.E ⊕ Key V n → ℚ :=
  Sum.elim (D.refundLine u).mass (fun _ => 0)

theorem refund_bounds (hu : InternalFlow x u S) (e : D.E) :
    0 ≤ (D.refundLine u).mass e ∧ (D.refundLine u).mass e ≤ D.line.mass e := by
  have hn : 0 ≤ D.line.mass e := D.gates.nn e
  refine ⟨mul_nonneg hn (div_nonneg (hu.nonneg _) (D.feasible.nonneg _)),
    mul_le_of_le_one_right hn ?_⟩
  rcases (D.feasible.nonneg e.1.1).eq_or_lt with hz|hp
  · simp [← hz]
  · exact (div_le_one hp).mpr (hu.le _)

theorem refund_sum (hu : InternalFlow x u S) (w : V × V → ℚ) :
    ∑ a, (D.refundLine u).amount a * w a.1 = ∑ e, σ * u e * w e := by
  trans ∑ e, σ * x e * (u e / x e * w e)
  · simpa only [refundLine,line,mul_assoc] using
      aggregate D.zero D.feasible.nonneg D.full (fun e => u e / x e * w e) σ
  refine sum_congr rfl fun e _ => ?_
  rcases (hu.nonneg e).eq_or_lt with hz|hp
  · simp [← hz]
  rw [← mul_assoc, mul_assoc σ, mul_div_cancel₀ _ (hp.trans_le (hu.le e)).ne']

theorem refund_flow (hu : InternalFlow x u S) :
    Circulation (D.refundLine u).arc (D.refundLine u).amount := by
  intro p
  rw [net]
  change (∑ a, (D.refundLine u).amount a * (p a.1.1 - p a.1.2)) = 0
  rw [D.refund_sum hu (fun e => p e.1 - p e.2)]
  simp only [Fintype.sum_prod_type,mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => σ * u (i,j) * p j)]
  apply sub_eq_zero.mpr
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,← sum_mul,← mul_sum,← mul_sum,sub_eq_zero.mp (hu.balance i)]

theorem refund_bypass (hu : InternalFlow x u S) (ht : ∀ i, Disjoint (T i) S)
    {a : D.Label} (ha : (D.refundLine u).amount a ≠ 0) (j : Fin (n+n)) :
    D.line.action a j = none := by
  have hp : 0 < u a.1 := (hu.nonneg _).lt_of_ne fun hz => ha (by simp [refundLine,← hz])
  obtain ⟨hi,hj⟩ := hu.inside _ hp
  cases h : D.line.action a j with
  | none => rfl
  | some p =>
    obtain ⟨g,k⟩ := p
    cases j using Fin.addCases with
    | left v =>
      rw [← Fin.rev_rev v,D.tail_eq] at h
      exact (disjoint_left.mp (ht v.rev) (hits (stamped h).2.2).1 hi).elim
    | right i =>
      rw [D.head_eq] at h
      exact (disjoint_left.mp (ht i) (hits (stamped h).2.2).1 hj).elim

theorem refund_loads (hu : InternalFlow x u S) (ht : ∀ i, Disjoint (T i) S) :
    (D.refundLine u).Loads (fun _ => 0) := by
  intro b w
  simp only [zero_mul,sum_const_zero]
  refine sum_eq_zero fun a _ => sum_eq_zero fun i _ => ?_
  by_cases ha : (D.refundLine u).amount a = 0
  · rw [ha,zero_mul]
  change _ * D.line.assign b w a i = 0
  simp [Line.assign,D.refund_bypass hu ht ha i]

theorem refund_balanced (hu : InternalFlow x u S) (ht : ∀ i, Disjoint (T i) S) :
    Circulation (insertGates D.line.wire) (D.refund u) :=
  insert_balanced ((D.refundLine u).balance (D.refund_flow hu) (D.refund_loads hu ht))
    ((D.refundLine u).stock (D.refund_loads hu ht))

theorem refund_fee (hu : InternalFlow x u S) (ht : ∀ i, Disjoint (T i) S)
    (e : D.E) (he : (D.refundLine u).mass e ≠ 0) (o : Bool) (f : V → Key V n → ℚ) :
    D.fee o f e = 0 := by
  cases o
  · cases h : (D.line.wire e).2 with
    | inl v => simp [fee,arm,h]
    | inr k =>
      obtain ⟨i,g,_,hi⟩ := D.line.input h
      rw [D.refund_bypass hu ht he i] at hi
      contradiction
  · cases h : (D.line.wire e).1 with
    | inl v => simp [fee,arm,h]
    | inr k =>
      obtain ⟨i,g,_,hi⟩ := D.line.output h
      rw [D.refund_bypass hu ht he i] at hi
      contradiction

theorem refund_bill (hu : InternalFlow x u S) (ht : ∀ i, Disjoint (T i) S)
    (d : V → V → ℚ) (a : Fin n → Tariff V) :
    (D.program d a).bill (D.refund u) = σ * price d u := by
  rw [Circuit.bill,Fintype.sum_sum_type]
  change (∑ e, D.wirePrice d (entry a) (exitCost a) e * (D.refundLine u).mass e) +
    (∑ g, centerCost a g * 0) = _
  simp only [mul_zero,sum_const_zero,add_zero]
  trans ∑ e, charge d ((D.refundLine u).left (Layout.center n) e)
    ((D.refundLine u).leg (Layout.center n) e) * (D.refundLine u).mass e
  · refine sum_congr rfl fun e _ => ?_
    by_cases he : (D.refundLine u).mass e = 0
    · rw [he,mul_zero,mul_zero]
    rw [wirePrice,D.refund_fee hu ht e he,D.refund_fee hu ht e he,add_zero,add_zero]
    rfl
  rw [Line.physical]
  simp only [mul_comm (d _ _) ((D.refundLine u).amount _)]
  change (∑ r, (D.refundLine u).amount r * d r.1.1 r.1.2) = _
  rw [D.refund_sum hu (fun e => d e.1 e.2),Fintype.sum_prod_type,price,mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

end Ledger
end ATSP.Scaled
