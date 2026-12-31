/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Slab
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An exact, finite grid of levels

Distances from one endpoint of a diameter have a common denominator.
This grid is used only in the existence proof.
-/

@[expose] public section
namespace ATSP.Reduction

variable {V : Type*}

structure Grid (c : DirectedMetric V) (U : Finset V) where
  f : V → ℕ
  m : ℕ
  D : ℚ
  d : ℚ
  pos : 0 < D
  size : (m:ℚ) = D*d
  diam : RangeBound c U d
  base : ∃ a ∈ U, f a = 0
  top : ∃ z ∈ U, f z = m
  le : ∀ i ∈ U, f i ≤ m
  jump : ∀ i j, (f j:ℚ) ≤ f i + D*c.cost i j

variable {c : DirectedMetric V} {U : Finset V}

theorem scaled_integer {q : ℚ} (hq : 0 ≤ q) {D : ℕ} (h : q.den ∣ D) :
    ∃ n : ℕ, (n:ℚ) = (D:ℚ)*q := by
  obtain ⟨k,rfl⟩ := h
  have hp : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  have he := (div_eq_iff hp.ne').mp q.num_div_den
  refine ⟨q.num.toNat*k,?_⟩
  have hh : (q.num.toNat:ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [Nat.cast_mul,Nat.cast_mul,hh,he]
  ring

theorem grid_exists [Fintype V] (c : DirectedMetric V) (h : U.Nonempty) :
    Nonempty (Grid c U) := by
  obtain ⟨⟨a,z⟩,haz,hd⟩ := Finset.exists_max_image (U ×ˢ U) (fun e => c.cost e.1 e.2)
    (h.product h)
  obtain ⟨ha,hz⟩ := Finset.mem_product.mp haz
  let D := ∏ i, (c.cost a i).den
  have hp : 0 < D := by
    classical
    unfold D
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => rw [Finset.prod_insert hi]; exact Nat.mul_pos (Rat.den_pos _) ih
  have hp' : (0:ℚ) < D := by exact_mod_cast hp
  have hD (i : V) : (c.cost a i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (c.cost a j).den) (Finset.mem_univ _)
  choose f hf using fun i => scaled_integer (c.nonneg a i) (hD i)
  have hc : RangeBound c U (c.cost a z) := fun i hi j hj =>
    hd (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)
  refine ⟨f,f z,D,c.cost a z,hp',hf z,hc,⟨a,ha,?_⟩,⟨z,hz,rfl⟩,?_,?_⟩
  · have hh := hf a
    rw [c.diag,mul_zero] at hh
    exact_mod_cast hh
  · intro i hi
    have hh := mul_le_mul_of_nonneg_left (hc _ ha _ hi) hp'.le
    rw [← hf,← hf] at hh
    exact_mod_cast hh
  · intro i j
    rw [hf,hf,← mul_add]
    exact mul_le_mul_of_nonneg_left (c.triangle _ _ _) hp'.le

namespace Grid

def levels (G : Grid c U) := Finset.Ioc 0 G.m

theorem all (G : Grid c U) : slab U G.f 0 (G.m+1) = U := by
  ext i
  rw [mem_slab]
  exact ⟨fun h => h.1,fun h => ⟨h,Nat.zero_le _,Nat.lt_succ_iff.mpr (G.le i h)⟩⟩

theorem splits (G : Grid c U) {k : ℕ} (h : k ∈ G.levels) :
    (∃ i ∈ U, G.f i < k) ∧ (∃ j ∈ U, k ≤ G.f j) := by
  obtain ⟨a,ha,fa⟩ := G.base
  obtain ⟨z,hz,fz⟩ := G.top
  rw [levels,Finset.mem_Ioc] at h
  exact ⟨⟨a,ha,fa.symm ▸ h.1⟩,⟨z,hz,fz.symm ▸ h.2⟩⟩

end Grid
end ATSP.Reduction
