/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scaled.Charges
public import ATSP.Deletion.Connected
public import ATSP.Path.Circuit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Combining a rounded circuit with the closed seed walk -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Network.Portions Network.Stages Deletion

open Attachment ATSP.Path Cslib.Algorithms.Lean.TSP
variable {V U E : Type*} [DecidableEq V] [Fintype V] [Fintype E] {B : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {N : Circuit U E} {z : E → ℚ} {site : U → V} {w : E → List V}

omit [Fintype V] in
theorem integral (hz : N.Rounding z) (site : U → V) (w : E → List V) :
    Multiplicities (N.result z site w) := by
  intro a
  choose f hf using hz.integral
  choose g hg using fun e => visits_integral (site (N.edge e).1) (w e) a
  exact ⟨∑ e, f e * g e,by simp [Circuit.result,hf,hg]⟩

theorem balanced (hz : N.Rounding z)
    (hw : ∀ e, z e ≠ 0 → SupportWalk x (site (N.edge e).1) (site (N.edge e).2) (w e))
    (i : V) : div (N.result z site w) i = 0 := by
  let p (u : U) : ℚ := if i = site u then 1 else 0
  rw [← hz.conserved p,net]
  simp only [Circuit.result,div]
  rw [sum_comm (s := (univ : Finset V)),sum_comm (s := (univ : Finset V)),← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum,← mul_sum,← mul_sub]
  by_cases h : z e = 0
  · rw [h,zero_mul,zero_mul]
  have hb := visits_boundary (site (N.edge e).1) (w e) i
  rw [(hw e h).2] at hb
  exact congrArg (z e * ·) hb

theorem price_result (c : V → V → ℚ) (z : E → ℚ) (site : U → V) (w : E → List V) :
    price c (N.result z site w) = ∑ e, charge c (site (N.edge e).1) (w e) * z e := by
  rw [price,← Fintype.sum_prod_type' (f := fun i j => c i j * N.result z site w (i,j))]
  simp only [Circuit.result,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← visits_cost,Fintype.sum_prod_type,price,sum_mul]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The seed is a fixed closed walk. Its cost is added exactly once. -/
theorem seed_tour (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    {u : V} {l : List V} (hs : finish u l = u) (hz : N.Rounding z)
    (hw : ∀ e, z e ≠ 0 → SupportWalk x (site (N.edge e).1) (site (N.edge e).2) (w e))
    (hc : (∑ e, charge (toll Y) (site (N.edge e).1) (w e) * z e) ≤ N.bill z)
    (hl : ∀ M, Uniform M (u :: l).toFinset →
      (∀ e, z e ≠ 0 → ∀ i ∈ site (N.edge e).1 :: w e, site (N.edge e).1 ∈ M ↔ i ∈ M) →
      Uniform M univ) :
    ∃ ys, Hamiltonian r r ys ∧ walkCost c.cost r ys r ≤ charge c.cost u l + N.bill z := by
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
  obtain ⟨ys,hy,hw'⟩ := hd.hamiltonian hi hb
  refine ⟨ys,hy,(hw' c).trans ?_⟩
  have he : price c.cost (visits u l + y) = price c.cost (visits u l) + price c.cost y := by
    simp only [price,Pi.add_apply,mul_add,sum_add_distrib]
  rw [he,visits_cost,price_result,Circuit.tolls sys hz hw]
  exact add_le_add le_rfl hc

end ATSP.Scaled
