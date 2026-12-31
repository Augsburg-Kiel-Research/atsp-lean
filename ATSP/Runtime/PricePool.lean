/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Decode
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial enumeration of priced shores from any primal optimum -/

@[expose] public section
namespace ATSP.Prices.Compact
open Matrix Finset Network.Portions

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
    {b : V → ℚ} {c x : Amount V} {z : Col B → ℚ}

variable {p : Point V}

omit [DecidableEq V] in
theorem fee_nn (h : Fits B b c x p) : 0 ≤ fee p :=
  add_nonneg (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.nn _ _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.pos _ _)

/-- Enumerate only actual level sets. Empty levels contribute nothing. -/
def pool (p : Point V) : Finset (Finset V) :=
  univ.biUnion fun t => (steps p t).image (layer p t)

omit [DecidableEq V] in
theorem steps_le (p : Point V) (t : V) : (steps p t).card ≤ Fintype.card V := by
  have h : steps p t ⊆ univ.image (p.height t) := by
    intro d hd
    obtain ⟨hl,hh⟩ := mem_filter.mp hd
    exact (mem_insert.mp hl).resolve_left hh.ne'
  exact (card_le_card h).trans (card_image_le.trans_eq card_univ)

theorem pool_le (p : Point V) : (pool p).card ≤ Fintype.card V ^ 2 := by
  have h := card_biUnion_le (s := (univ : Finset V))
    (t := fun t => (steps p t).image (layer p t))
  refine h.trans ((sum_le_sum (g := fun _ => Fintype.card V)
    (fun t _ => card_image_le.trans (steps_le p t))).trans_eq ?_)
  simp [sq]

theorem priced_mem {S : Shore B} (h : prices p B S ≠ 0) : S.val ∈ pool p := by
  by_contra hn
  apply h
  refine sum_eq_zero fun t _ => sum_eq_zero fun d hd => ite_eq_right ?_
  intro he
  exact hn (mem_biUnion.mpr ⟨t,mem_univ _,mem_image.mpr ⟨d,hd,he⟩⟩)

theorem valid_pool (h : Fits B b c x p) {T : Finset V} (ht : T ∈ pool p) :
    T.Nonempty ∧ Disjoint T B := by
  obtain ⟨t,_,hT⟩ := mem_biUnion.mp ht
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hT
  exact ⟨⟨t,(layer_valid h hd).1⟩,(layer_valid h hd).2⟩

end ATSP.Prices.Compact
