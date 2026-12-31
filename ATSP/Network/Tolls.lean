/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Circuit
public import ATSP.Path.Tolls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tolls and marks on an expanded circuit

Each used label carries a support walk. Accounting is for the total
realization since potentials need not vanish on individual arms. A closed
marking of this realization is constant on every used walk. -/

@[expose] public section
namespace ATSP.Network
open Finset ATSP.Path Attachment

variable {V U E : Type*} [Fintype E] {C : Circuit U E} {z : E → ℚ}

theorem Circuit.Rounding.nn (h : C.Rounding z) (e : E) : 0 ≤ z e := by
  obtain ⟨k,hk⟩ := h.integral e
  exact hk.symm ▸ (Nat.cast_nonneg k : (0 : ℚ) ≤ k)

variable [DecidableEq V] [Fintype V] {B S : Finset V} {s : U → V} {w : E → List V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π b : V → ℚ} {c : DirectedMetric V}

theorem Circuit.tolls (sys : Prices.System b (Prices.arcCost c) x Y π)
    (h : C.Rounding z)
    (hw : ∀ e, z e ≠ 0 → SupportWalk x (s (C.edge e).1) (s (C.edge e).2) (w e)) :
    ∑ e, charge c.cost (s (C.edge e).1) (w e) * z e =
      ∑ e, charge (Path.toll Y) (s (C.edge e).1) (w e) * z e := by
  conv => rhs; rw [← sub_zero (∑ e, charge (Path.toll Y) (s (C.edge e).1) (w e) * z e), ← h.conserved (potential Y π ∘ s)]
  rw [net,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : z e = 0
  · simp [he]
  rw [walk_cost sys (hw e he)]
  simp only [Function.comp_apply]
  ring

omit [Fintype V] in
theorem visits_closed {u : V} {l : List V} (h : Closed (visits u l) S) :
    ∀ v ∈ u :: l, u ∈ S ↔ v ∈ S := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    have step : u ∈ S ↔ a ∈ S := by
      apply h
      rw [visits,Pi.add_apply,Pi.single_eq_same]
      exact add_pos_of_pos_of_nonneg zero_lt_one ((visits_integral a l).nonneg _)
    have ht : Closed (visits a l) S := by
      intro i j he
      apply h
      rw [visits,Pi.add_apply]
      exact add_pos_of_nonneg_of_pos (by simp [Pi.single_apply]; split <;> simp) he
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Iff.rfl
    · exact step.trans (ih ht v hv)

omit [Fintype V] in
theorem Circuit.link (h : C.Rounding z) (hc : Closed (C.result z s w) S)
    {e : E} (he : z e ≠ 0) :
    ∀ i ∈ s (C.edge e).1 :: w e, s (C.edge e).1 ∈ S ↔ i ∈ S := by
  apply visits_closed
  intro i j hp
  apply hc
  exact (mul_pos ((h.nn _).lt_of_ne (Ne.symm he)) hp).trans_le
    (single_le_sum (f := fun a => z a * visits (s (C.edge a).1) (w a) (i,j))
      (fun a _ => mul_nonneg (h.nn _) ((visits_integral _ _).nonneg _)) (mem_univ _))

/-- The gate proof only needs to propagate marks from used walks. -/
theorem Circuit.of_routes (sys : Prices.System b (Prices.arcCost c) x Y π)
    {fixed : ℚ}
    (expansion : ∀ z, C.Rounding z →
      ∃ (s : U → V) (w : E → List V) (Z : Finset V),
        (∀ e, z e ≠ 0 → SupportWalk x (s (C.edge e).1) (s (C.edge e).2) (w e)) ∧
        (∑ e, charge (Path.toll Y) (s (C.edge e).1) (w e) * z e) ≤ fixed + C.bill z ∧
        ∀ S, (∀ e, z e ≠ 0 → ∀ i ∈ s (C.edge e).1 :: w e, s (C.edge e).1 ∈ S ↔ i ∈ S) →
          Uniform S Z ∧ Attachment.Expansion S univ Z) :
    C.Decodes c fixed := by
  intro z h
  obtain ⟨s,w,Z,hw,hb,hl⟩ := expansion z h
  exact ⟨s,w,Z,fun e he => (hw e he).2,(tolls sys h hw).trans_le hb,
    fun S hc => hl S fun _ he => link h hc he⟩

end ATSP.Network
