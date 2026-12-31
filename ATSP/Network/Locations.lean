/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Gates
public import ATSP.Path.Tolls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Locations after rounding

The two ends of a central arc are located separately using the incident
positive labels. Arbitrary sites are assigned to unused ends. At a used
gate both sites have witnesses of positive fractional mass. -/

@[expose] public section
namespace ATSP.Network
open Finset
variable {U E G V : Type*} [Fintype E] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem label_for {d : E → U ⊕ G} {x : E → ℚ} {g : G}
    (hz : ∀ i, ∃ k : ℕ, x i = k) {i : E} (hi : d i = .inr g) (ho : x i ≠ 0) :
    0 < throughput d x g := by
  classical
  rw [throughput_eq]
  have nn (e : E) : 0 ≤ x e := by
    obtain ⟨k,hk⟩ := hz e
    rw [hk]
    exact Nat.cast_nonneg _
  exact ((nn _).lt_of_ne (Ne.symm ho)).trans_le
    (single_le_sum (f := x) (fun e _ => nn e) (mem_filter.mpr ⟨mem_univ _,hi⟩))

omit [Fintype G] in
theorem locate {d : E → U ⊕ G} {x : E → ℚ} (hz : ∀ i, ∃ k : ℕ, x i = k)
    (hu : ∀ g, throughput d x g ≤ 1) (r : V) (w : E → V) :
    ∃ p : G → V, (∀ e g, d e = .inr g → x e ≠ 0 → p g = w e) ∧
      ∀ g, 0 < throughput d x g → ∃ e, d e = .inr g ∧ x e = 1 ∧ p g = w e := by
  classical
  have one (g : G) : ∃ v, (∀ e, d e = .inr g → x e ≠ 0 → v = w e) ∧
      (0 < throughput d x g → ∃ e, d e = .inr g ∧ x e = 1 ∧ v = w e) := by
    by_cases h : 0 < throughput d x g
    · obtain ⟨i,hi,ho,unique⟩ := used_label d hz (hu g) h
      exact ⟨w i,fun e he hx => congrArg w (unique e he hx).symm,fun _ => ⟨i,hi,ho,rfl⟩⟩
    exact ⟨r,fun e he hx => (h (label_for hz he hx)).elim,fun ho => (h ho).elim⟩
  choose p hp h using one
  exact ⟨p,fun e g => hp g e,h⟩

namespace Gates

variable {A : Gates U E G} {u : E → ℚ} {v : G → ℚ} {z : E ⊕ G → ℚ}

theorem positions (h : (A.circuit u v).Rounding z) (r : V) (left right : E → V) :
    ∃ a b : G → V, (∀ e g, (A.wire e).2 = .inr g → z (.inl e) ≠ 0 → a g = right e) ∧
      (∀ e g, (A.wire e).1 = .inr g → z (.inl e) ≠ 0 → b g = left e) ∧
      ∀ g, z (.inr g) ≠ 0 →
        (∃ i, (A.wire i).2 = .inr g ∧ 0 < A.amount i ∧ a g = right i) ∧
        (∃ j, (A.wire j).1 = .inr g ∧ 0 < A.amount j ∧ b g = left j) := by
  have hn : ∀ e : E, ∃ k : ℕ, (z ∘ Sum.inl) e = k := fun e => h.integral _
  obtain ⟨a,ha,ha'⟩ := locate (d := fun e => (A.wire e).2) hn
    (fun g => (labels h g).2.1.trans_le (labels h g).2.2.2) r right
  obtain ⟨b,hb,hb'⟩ := locate (d := fun e => (A.wire e).1) hn
    (fun g => (labels h g).2.2.1.trans_le (labels h g).2.2.2) r left
  refine ⟨a,b,ha,hb,?_⟩
  intro g hg
  have hp : 0 < z (.inr g) := by
    obtain ⟨k,hk⟩ := h.integral (.inr g)
    exact (hk.symm ▸ (Nat.cast_nonneg k : (0:ℚ) ≤ k)).lt_of_ne (Ne.symm hg)
  obtain ⟨i,hi,hi',ha⟩ := ha' g (hp.trans_eq (labels h g).2.1.symm)
  obtain ⟨j,hj,hj',hb⟩ := hb' g (hp.trans_eq (labels h g).2.2.1.symm)
  exact ⟨⟨i,hi,positive h (hi'.trans_ne one_ne_zero),ha⟩,
    ⟨j,hj,positive h (hj'.trans_ne one_ne_zero),hb⟩⟩

end Gates
end ATSP.Network
