/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.FlowRun
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realizing a specific solver output as a tour -/

@[expose] public section
namespace ATSP.Runtime.Flow
open Finset ATSP.Network

variable {U E : Type*} [Fintype E] (C : Circuit U E)

open Cslib.Algorithms.Lean.TSP
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {z : E → ℚ} {s : U → V} {w : E → List V} {Z : Finset V}

/-- A decoder may choose the endpoints and walks after seeing the integral flow. -/
structure Expansion (c : DirectedMetric V) (b : ℚ) (z : E → ℚ) (s : U → V) (w : E → List V)
    (Z : Finset V) : Prop where
  ends : ∀ e, z e ≠ 0 → finish (s (C.edge e).1) (w e) = s (C.edge e).2
  cost : (∑ e, charge c.cost (s (C.edge e).1) (w e) * z e) ≤ b
  layers : Attachment.Layered (C.result z s w) Z

/-- The order on vertices is supplied explicitly to make the traversal executable. -/
def tour (z : E → ℚ) (s : U → V) (w : E → List V) (vertices : List V) (r : V) :=
  shortcut r r (euler vertices r (C.result z s w))

omit [Fintype V] in
theorem multiplicities (hz : C.Rounding z) (s : U → V) (w : E → List V) :
    Multiplicities (C.result z s w) := by
  intro a
  choose f hf using hz.integral
  choose g hg using fun e => visits_integral (s (C.edge e).1) (w e) a
  exact ⟨∑ e, f e * g e,by simp [Circuit.result,hf,hg]⟩

theorem charges (d : V → V → ℚ) (z : E → ℚ) (s : U → V) (w : E → List V) :
    price d (C.result z s w) = ∑ e, charge d (s (C.edge e).1) (w e) * z e := by
  let i := Fintype.equivFin E
  let a := fun e => visits (s (C.edge e).1) (w e)
  have he : C.result z s w = sumWires (z ∘ i.symm) (a ∘ i.symm) := by
    funext p
    exact Fintype.sum_equiv i _ _ fun e => by simp [a]
  rw [he,sumWires_cost]
  exact Fintype.sum_equiv i.symm _ _ fun k => by simp [a,visits_cost]

variable {C} {vertices : List V} {c : DirectedMetric V} {b : ℚ}

theorem Expansion.balanced (h : Expansion C c b z s w Z) (hz : C.Rounding z) (i : V) :
    div (C.result z s w) i = 0 := by
  let p (u : U) : ℚ := if i = s u then 1 else 0
  rw [← hz.conserved p,net]
  simp only [Circuit.result,div]
  rw [sum_comm (s := (univ : Finset V)),sum_comm (s := (univ : Finset V)),← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum,← mul_sum,← mul_sub]
  by_cases he : z e = 0
  · rw [he,zero_mul,zero_mul]
  have hb := visits_boundary (s (C.edge e).1) (w e) i
  rw [h.ends e he] at hb
  exact congrArg (z e * ·) hb

theorem Expansion.walk (h : Expansion C c b z s w Z) (hz : C.Rounding z)
    (hv : ∀ i, i ∈ vertices) (r : V) :
    EulerWalk r r (C.result z s w) (euler vertices r (C.result z s w)) := by
  have hm := multiplicities C hz s w
  apply euler_spec hv hm (fun i => (h.balanced hz i).trans (sub_self _).symm)
  intro S hs hr _
  by_contra! hle
  have hi := le_antisymm hle (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hm.nonneg _)
  have ho : outgoing (C.result z s w) S = 0 := by
    have e := sum_div (C.result z s w) S
    rw [hi, sub_zero, sum_eq_zero (fun i _ => h.balanced hz i)] at e
    exact e.symm
  obtain ⟨hZ,hW⟩ := h.layers S (Attachment.closed_of_no_entry hm.nonneg ho hi)
  obtain ⟨u,hu⟩ := hs
  exact hr (hW.lift hZ u (mem_univ _) r (mem_univ _) hu)

theorem Expansion.spec (h : Expansion C c b z s w Z) (hz : C.Rounding z)
    (hv : ∀ i, i ∈ vertices) (r : V) :
    Hamiltonian r r (tour C z s w vertices r) ∧ walkCost c.cost r (tour C z s w vertices r) r ≤ b := by
  obtain ⟨ha,hb⟩ := (h.walk hz hv r).shortcut_spec c
  rw [charges] at hb
  exact ⟨ha,hb.trans h.cost⟩

/-- If every gate is used at most H times and each decoded walk has at most L
arcs, the expansion contains at most one copy of this budget per label.
Neither the cost scale nor the magnitude of the prices enters this bound. -/
theorem Expansion.length (h : Expansion C c b z s w Z) (hz : C.Rounding z)
    (hv : ∀ i, i ∈ vertices) (r : V) {H L : ℕ} (hh : ∀ e, C.high e ≤ H)
    (hl : ∀ e, z e ≠ 0 → (w e).length ≤ L) :
    (euler vertices r (C.result z s w)).length ≤ Fintype.card E * (L * H) := by
  have one (u : V) (l : List V) : charge (fun _ _ => 1) u l = l.length := by
    induction l generalizing u with
    | nil => simp [charge]
    | cons v l ih => simp [charge,ih,add_comm]
  rw [← Nat.cast_le (α := ℚ), (h.walk hz hv r).length_eq, mass, charges]
  calc
    _ ≤ ∑ _e : E, (L:ℚ) * H := by
      refine sum_le_sum fun e _ => ?_
      rw [one]
      by_cases he : z e = 0
      · rw [he,mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact mul_le_mul (by exact_mod_cast hl e he)
          ((hz.range e).2.trans (by exact_mod_cast hh e))
          ((show (0:ℚ) ≤ C.low e by exact_mod_cast C.low_nn e).trans (hz.range e).1)
          (Nat.cast_nonneg _)
    _ = _ := by simp

theorem Expansion.work (h : Expansion C c b z s w Z) (hz : C.Rounding z)
    (hv : ∀ i, i ∈ vertices) (r : V) {H L : ℕ} (hh : ∀ e, C.high e ≤ H)
    (hl : ∀ e, z e ≠ 0 → (w e).length ≤ L) :
    let x := C.result z s w
    traceCalls vertices (fuel x) r x ≤ 2 * (Fintype.card E * (L * H)) + 1 := by
  dsimp only
  rw [traceCalls_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h.length hz hv r hh hl)) 1

theorem decoded {fixed : ℚ} (ho : Optimal C z) (hd : C.Decodes c fixed) :
    ∃ (s : U → V) (w : E → List V) (Z : Finset V), Expansion C c (fixed + C.bill C.mass) z s w Z := by
  obtain ⟨s,w,Z,he,hw,hz⟩ := hd _ ho.rounded
  exact ⟨s,w,Z,he,hw.trans (add_le_add_right ho.bound _),hz⟩

end ATSP.Runtime.Flow
