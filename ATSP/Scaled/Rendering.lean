/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Observation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Choosing the route of each used gate after rounding -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {n : ℕ} {x : Amount V}
    {B S W M : Finset V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {F : Control f S} {i j : Fin n} {σ τ : ℚ}
    {D : Ledger x (fun i => (f i).zone) σ τ}

set_option synthInstance.maxSize 512

variable {a : Fin n → Tariff V} {z : D.E ⊕ Key V n → ℚ}

def carrier (D : Ledger x (fun i => (f i).zone) σ τ) (z : D.E ⊕ Key V n → ℚ)
    (a : Fin n → Tariff V) (i : Fin n) :=
  (a i).host (Ledger.used (D := D) z i)

structure Rendering (p : D.Placement z) (a : Fin n → Tariff V) where
  gates : Key V n → List V
  route : ∀ k, z (.inr k) ≠ 0 → Path.Route x (f k.1).zone (p.start k) (p.stop k) (gates k)
  bound : ∀ k, z (.inr k) ≠ 0 → charge (Path.toll Y) (p.start k) (gates k) ≤ Ledger.allowance p a k
  visit : ∀ k, z (.inr k) ≠ 0 → k.2 = carrier D z a k.1 →
    ((f k.1).i :: (f k.1).l).toFinset ⊆ (p.start k :: gates k).toFinset

theorem render (hz : (D.program (Path.toll Y) a).Rounding z) (p : D.Placement z)
    (hs : ∀ i, (a i).Covers (D.p i) (f i)) : Nonempty (Rendering p a) := by
  have one (k : Key V n) : ∃ l, z (.inr k) ≠ 0 →
      Path.Route x (f k.1).zone (p.start k) (p.stop k) l ∧
      charge (Path.toll Y) (p.start k) l ≤ Ledger.allowance p a k ∧
      (k.2 = carrier D z a k.1 → ((f k.1).i :: (f k.1).l).toFinset ⊆ (p.start k :: l).toFinset) := by
    by_cases h : z (.inr k) = 0
    · exact ⟨[],fun hh => (hh h).elim⟩
    obtain ⟨q,r,hq,hr,hu,hv⟩ := Ledger.contacts hz p k h
    obtain ⟨l,hl⟩ := hs k.1 (Ledger.used (D := D) z k.1) k.2 q r hu hv (by
      intro hk
      apply decide_eq_true
      rwa [← hk])
    refine ⟨l,fun _ => ?_⟩
    unfold Ledger.allowance Ledger.credit
    rw [← hq,← hr]
    exact ⟨hl.1,hl.2.1,fun e => (hl.2.2 e).1⟩
  choose L hL using one
  exact ⟨⟨L,fun k h => (hL k h).1,fun k h => (hL k h).2.1,fun k h => (hL k h).2.2⟩⟩

namespace Rendering
variable {p : D.Placement z} (w : Rendering p a)

def site (p : D.Placement z) : Place V D.Label (n+n) ⊕ Key V n × Bool → V :=
  Sum.elim (D.line.base (Layout.center n)) fun k => if k.2 then p.stop k.1 else p.start k.1

def walks : D.E ⊕ Key V n → List V := Sum.elim D.leg w.gates

theorem left {e : D.E} (h : z (.inl e) ≠ 0) :
    site p (Network.port true (D.line.wire e).1) = D.left e := by
  cases he : (D.line.wire e).1 with
  | inl v => exact (D.line.start_place _ he).symm
  | inr k => exact p.fromGate e k he h

theorem right {e : D.E} (h : z (.inl e) ≠ 0) :
    site p (Network.port false (D.line.wire e).2) = D.right e := by
  cases he : (D.line.wire e).2 with
  | inl v => exact (D.line.stop_place _ he).symm
  | inr k => exact p.into e k he h

theorem supported (hz : (D.program (Path.toll Y) a).Rounding z) :
    ∀ e, z e ≠ 0 → Path.SupportWalk x (site p ((D.program (Path.toll Y) a).edge e).1)
      (site p ((D.program (Path.toll Y) a).edge e).2) (w.walks e) := by
  rintro (e|k) h
  · change Path.SupportWalk x (site p (Network.port true (D.line.wire e).1))
      (site p (Network.port false (D.line.wire e).2)) (D.leg e)
    rw [left h,right h]
    exact D.line.supported _ D.supported _ (Gates.positive (A := D.gates) hz h)
  exact (w.route k h).walk

theorem bill (hz : (D.program (Path.toll Y) a).Rounding z) :
    ∑ e, charge (Path.toll Y) (site p ((D.program (Path.toll Y) a).edge e).1)
      (w.walks e) * z e ≤ (D.program (Path.toll Y) a).bill z := by
  rw [Ledger.bill hz p, Fintype.sum_sum_type]
  apply add_le_add
  · refine sum_le_sum fun e _ => ?_
    by_cases h : z (.inl e) = 0
    · simp [h]
    change charge _ (site p (Network.port true (D.line.wire e).1)) (D.leg e) * _ ≤ _
    rw [left h]
  refine sum_le_sum fun k _ => ?_
  by_cases h : z (.inr k) = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (w.bound k h) (hz.nn _)

end Rendering

end ATSP.Scaled
