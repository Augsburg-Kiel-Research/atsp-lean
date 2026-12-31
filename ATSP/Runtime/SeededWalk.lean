/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.BoundedRender
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The prescribed Euler traversal after attaching a closed seed -/

set_option synthInstance.maxSize 1024
@[expose] public section
noncomputable section
namespace ATSP.Runtime
open Scaled Finset Network Deletion
open Attachment ATSP.Path Cslib.Algorithms.Lean.TSP
variable {V U E : Type*} [DecidableEq V] [Fintype V] [Fintype E] {B : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {N : Circuit U E} {z : E → ℚ} {site : U → V} {w : E → List V}


theorem layered_walk {x : Amount V} {Z : Finset V} (h : Layered x Z)
    {s t : V} (hm : Multiplicities x) (hb : Boundary s t x) {vs : List V} (hv : ∀ i, i ∈ vs) :
    EulerWalk s t x (euler vs s x) := by
  apply euler_spec hv hm hb
  intro S hs h₁ h₂
  by_contra! hle
  have hi := le_antisymm hle (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hm.nonneg _)
  have ho : outgoing x S = 0 := by
    have e := sum_div x S
    rw [hi, sub_zero, sum_eq_zero] at e
    · exact e.symm
    · intro i h
      rw [hb]
      simp [show i ≠ s from fun he => h₁ (he ▸ h),show i ≠ t from fun he => h₂ (he ▸ h)]
  obtain ⟨hZ,hW⟩ := h S (closed_of_no_entry hm.nonneg ho hi)
  obtain ⟨u,hu⟩ := hs
  exact h₁ (hW.lift hZ u (mem_univ _) s (mem_univ _) hu)


theorem seeded_walk {vs : List V} (hvlist : ∀ i, i ∈ vs) (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (hz : N.Rounding z)
    (hw : ∀ e, z e ≠ 0 → SupportWalk x (site (N.edge e).1) (site (N.edge e).2) (w e))
    (hc : (∑ e, charge (toll Y) (site (N.edge e).1) (w e) * z e) ≤ N.bill z)
    (hl : ∀ M, Uniform M (u :: l).toFinset →
      (∀ e, z e ≠ 0 → ∀ i ∈ site (N.edge e).1 :: w e, site (N.edge e).1 ∈ M ↔ i ∈ M) →
      Uniform M univ) :
    let q := visits u l + N.result z site w
    EulerWalk r r q (euler vs r q) ∧ price c.cost q ≤ charge c.cost u l + N.bill z := by
  let y := N.result z site w
  have hm := integral hz site w
  have hv := visits_integral u l
  have hi : Multiplicities (visits u l + y) := by
    intro e
    obtain ⟨j,hj⟩ := hm e
    obtain ⟨k,hk⟩ := hv e
    exact ⟨k+j,by rw [Pi.add_apply,hk,show y e = j from hj,Nat.cast_add]⟩
  have hb : Boundary r r (visits u l + y) := by
    intro i
    have h := visits_boundary u l i
    rw [hs,sub_self] at h
    rw [sub_self]
    change Cslib.Algorithms.Lean.MaxFlow.realNetOut _ i = _
    rw [Cslib.Algorithms.Lean.MaxFlow.realNetOut_add]
    change div (visits u l) i + div (N.result z site w) i = 0
    rw [h,balanced hz hw,add_zero]
  have hd : Layered (visits u l + y) (u :: l).toFinset := by
    intro M h
    have hu : Closed (visits u l) M := fun i j e =>
      h i j (add_pos_of_pos_of_nonneg e (hm.nonneg _))
    have hy : Closed y M := fun i j e =>
      h i j (add_pos_of_nonneg_of_pos (hv.nonneg _) e)
    have hseed : Uniform M (u :: l).toFinset := fun i hi j hj =>
      (visits_closed hu j (List.mem_toFinset.mp hj)).mp ∘
        (visits_closed hu i (List.mem_toFinset.mp hi)).mpr
    exact ⟨hseed,expanded (hl M hseed (fun _ he => Circuit.link hz hy he)) ⟨u,by simp⟩⟩
  refine ⟨layered_walk hd hi hb hvlist,?_⟩
  have he : price c.cost (visits u l + y) = price c.cost (visits u l) + price c.cost y := by
    simp only [price,Pi.add_apply,mul_add,sum_add_distrib]
  rw [he,visits_cost,price_result,Circuit.tolls sys hz hw]
  exact add_le_add le_rfl hc


omit [Fintype V] [DecidableEq V] in
theorem count_units (u : V) (l : List V) : charge (fun _ _ => 1) u l = l.length := by
  induction l generalizing u with
  | nil => simp [charge]
  | cons v l ih => simp [charge,ih,add_comm]

theorem seeded_mass (N : Circuit U E) (u : V) (l : List V)
    (z : E → ℚ) (site : U → V) (w : E → List V) :
    mass (visits u l + N.result z site w) = (l.length : ℚ) + ∑ e, ((w e).length : ℚ) * z e := by
  have he (d : V → V → ℚ) (a b : Amount V) : price d (a + b) = price d a + price d b := by
    simp only [price,Pi.add_apply,mul_add,sum_add_distrib]
  rw [mass,he,visits_cost,price_result]
  simp only [count_units]

end ATSP.Runtime
