/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Packing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Decoding heights by at most n level sets per terminal -/

@[expose] public section
namespace ATSP.Prices.Compact
open Matrix Finset Network.Portions

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
    {b : V → ℚ} {c x : Amount V} {z : Col B → ℚ}

variable {p : Point V} {t : V}

def levels (p : Point V) (t : V) := insert 0 (univ.image (p.height t))

def steps (p : Point V) (t : V) := (levels p t).filter (0 < ·)

def layer (p : Point V) (t : V) (d : ℚ) := univ.filter (fun v => d ≤ p.height t v)

def prices (p : Point V) (B : Finset V) (S : Shore B) : ℚ :=
  ∑ t, ∑ d ∈ steps p t, if layer p t d = S.val then delta (levels p t) d else 0

def decode (p : Point V) (B : Finset V) : Col B → ℚ := Sum.elim (prices p B) p.π

omit [DecidableEq V] in
theorem layer_valid (h : Fits B b c x p) {d : ℚ} (hd : d ∈ steps p t) :
    t ∈ layer p t d ∧ Disjoint (layer p t d) B := by
  obtain ⟨hl,hh⟩ := mem_filter.mp hd
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,disjoint_left.mpr ?_⟩
  · obtain ⟨v,_,rfl⟩ := mem_image.mp ((mem_insert.mp hl).resolve_left hh.ne')
    exact h.top _ _
  · intro v hv hb
    exact hh.not_ge ((mem_filter.mp hv).2.trans_eq (h.zero _ _ hb))

theorem levels_eval (h : Fits B b c x p) (t v : V) :
    (∑ d ∈ steps p t, if v ∈ layer p t d then delta (levels p t) d else 0) = p.height t v := by
  have he := sum_delta (C := levels p t) (t := p.height t v)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))) (h.nn t v)
  rw [sum_filter] at he
  refine Eq.trans ?_ he
  rw [steps,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : 0 < d
  · simp [hd,layer]
  have hz : delta (levels p t) d = 0 := max_eq_left
    (sub_nonpos.mpr ((le_of_not_gt hd).trans (prev_nn _ _)))
  simp [hd,hz]

theorem charge_layers (h : Fits B b c x p) (f : Finset V → ℚ) :
    (∑ S : Shore B, prices p B S * f S.val) =
      ∑ t, ∑ d ∈ steps p t, delta (levels p t) d * f (layer p t d) := by
  simp only [prices,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨ht,hb⟩ := layer_valid h hd
  let R : Shore B := ⟨layer p t d,⟨t,ht⟩,hb⟩
  rw [sum_eq_single R]
  · simp [R]
  · intro S _ hn
    rw [ite_eq_right (fun he => hn (Subtype.ext he.symm)),zero_mul]
  · simp

theorem total (h : Fits B b c x p) :
    (∑ S : Shore B, prices p B S) = ∑ t, p.height t t := by
  have he := charge_layers h (fun _ => 1)
  simp only [mul_one] at he
  refine he.trans (sum_congr rfl fun t _ => ?_)
  exact (sum_congr rfl fun d hd => (ite_eq_left (layer_valid h hd).1).symm).trans
    (levels_eval h t t)

theorem at_vertex (h : Fits B b c x p) (v : V) :
    (∑ S : Shore B, if v ∈ S.val then prices p B S else 0) = ∑ t, p.height t v := by
  have he := charge_layers h (fun S => if v ∈ S then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at he
  exact he.trans (sum_congr rfl fun t _ => levels_eval h t v)

end ATSP.Prices.Compact
