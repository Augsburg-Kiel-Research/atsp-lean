/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Circuit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Loopless assignment by a circulation

Each right vertex returns one unit to its left copy. The arcs from
left to right form the assignment matrix. Their diagonal capacities
are zero, so every integral solution is a fixed-point-free assignment.
The starting fractional solution divides one unit equally among the
other vertices.
-/

@[expose] public section
namespace ATSP.Runtime.Assignment
open Network Finset

variable {U : Type} [Fintype U] [DecidableEq U]

def edge : U ⊕ U × U → (U ⊕ U) × (U ⊕ U)
  | .inl i => (.inr i,.inl i)
  | .inr (i,j) => (.inl i,.inr j)

def low : U ⊕ U × U → ℤ
  | .inl _ => 1
  | .inr _ => 0

def high : U ⊕ U × U → ℤ
  | .inl _ => 1
  | .inr (i,j) => if i = j then 0 else 1

def share (U : Type) [Fintype U] := 1 / ((Fintype.card U : ℚ) - 1)

def mass : U ⊕ U × U → ℚ
  | .inl _ => 1
  | .inr (i,j) => if i = j then 0 else share U

omit [DecidableEq U] in
theorem net_eq (z : U ⊕ U × U → ℚ) (π : U ⊕ U → ℚ) :
    net edge z π =
      (∑ i, ((∑ j, z (.inr (i,j))) - z (.inl i)) * π (.inl i)) +
      (∑ j, (z (.inl j) - ∑ i, z (.inr (i,j))) * π (.inr j)) := by
  simp only [net,Fintype.sum_sum_type,Fintype.sum_prod_type,edge,mul_sub,sub_mul,sum_mul,
    sum_sub_distrib]
  rw [sum_comm (f := fun i j => z (.inr (i,j)) * π (.inr j))]
  ring

omit [DecidableEq U] in
theorem balanced {z : U ⊕ U × U → ℚ} (back : ∀ i, z (.inl i) = 1)
    (rows : ∀ i, ∑ j, z (.inr (i,j)) = 1)
    (cols : ∀ j, ∑ i, z (.inr (i,j)) = 1) :
    Circulation edge z := by
  intro π
  rw [net_eq]
  simp [rows,cols,back]

omit [DecidableEq U] in
theorem share_spec (h : 2 ≤ Fintype.card U) :
    0 ≤ share U ∧ share U ≤ 1 ∧ ((Fintype.card U : ℚ) - 1) * share U = 1 := by
  have hn : (2 : ℚ) ≤ Fintype.card U := by exact_mod_cast h
  have hp : 0 < (Fintype.card U : ℚ) - 1 := by linarith
  unfold share
  exact ⟨div_nonneg zero_le_one hp.le,(div_le_iff₀ hp).mpr (by linarith),
    mul_div_cancel₀ _ hp.ne'⟩

theorem mass_row (h : 2 ≤ Fintype.card U) (i : U) : ∑ j, mass (.inr (i,j)) = 1 := by
  calc
    _ = ∑ j, (share U - if i = j then share U else 0) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases he : i = j <;> simp [mass,he]
    _ = (Fintype.card U : ℚ) * share U - share U := by
      simp [sum_sub_distrib]
    _ = ((Fintype.card U : ℚ) - 1) * share U := by ring
    _ = 1 := (share_spec h).2.2

theorem mass_col (h : 2 ≤ Fintype.card U) (j : U) : ∑ i, mass (.inr (i,j)) = 1 := by
  simpa only [mass,eq_comm] using mass_row h j

def circuit (d : U → U → ℚ) (h : 2 ≤ Fintype.card U) :
    Circuit (U ⊕ U) (U ⊕ U × U) where
  edge := edge
  low := low
  high := high
  toll := Sum.elim (fun _ => 0) (fun e => d e.1 e.2)
  mass := mass
  range := by
    rintro (i|⟨i,j⟩)
    · simp [low,high,mass]
    · by_cases he : i = j
      · simp [low,high,mass,he]
      · simpa [low,high,mass,he] using And.intro (share_spec h).1 (share_spec h).2.1
  low_nn := by rintro (i|e) <;> simp [low]
  balanced := balanced (fun _ => rfl) (mass_row h) (mass_col h)

variable (d : U → U → ℚ) (h : 2 ≤ Fintype.card U)

theorem bill (z : U ⊕ U × U → ℚ) :
    (circuit d h).bill z = ∑ i, ∑ j, d i j * z (.inr (i,j)) := by
  simp [Circuit.bill,Fintype.sum_sum_type,Fintype.sum_prod_type,circuit]

theorem encode (σ : Equiv.Perm U) (hs : ∀ i, σ i ≠ i) :
    ∃ w, (circuit d h).Rounding w ∧ (circuit d h).bill w = ∑ i, d i (σ i) := by
  let w : U ⊕ U × U → ℚ :=
    Sum.elim (fun _ => 1) fun e => if σ e.1 = e.2 then 1 else 0
  have rows (i : U) : ∑ j, w (.inr (i,j)) = 1 := by simp [w]
  have cols (j : U) : ∑ i, w (.inr (i,j)) = 1 := by
    simp [w,← σ.eq_symm_apply]
  refine ⟨w,⟨balanced (fun _ => rfl) rows cols,?_,?_⟩,?_⟩
  · rintro (i|⟨i,j⟩)
    · simp [circuit,low,high,w]
    · by_cases he : i = j
      · subst j
        simp [circuit,low,high,w,hs]
      · by_cases hp : σ i = j <;> simp [circuit,low,high,w,he,hp]
  · rintro (i|⟨i,j⟩)
    · exact ⟨1,by simp [w]⟩
    · by_cases hp : σ i = j
      · exact ⟨1,by simp [w,hp]⟩
      · exact ⟨0,by simp [w,hp]⟩
  · rw [bill]
    simp [w,mul_ite]

variable {d h} {z : U ⊕ U × U → ℚ}

theorem decode (hz : (circuit d h).Rounding z) :
    (∀ i, ∑ j, z (.inr (i,j)) = 1) ∧ (∀ j, ∑ i, z (.inr (i,j)) = 1) ∧
    (∀ i j, z (.inr (i,j)) = 0 ∨ z (.inr (i,j)) = 1) ∧ (∀ i, z (.inr (i,i)) = 0) := by
  have fixed (i : U) : z (.inl i) = 1 := by
    have hh := hz.range (.inl i)
    simp [circuit,low,high] at hh
    exact le_antisymm hh.2 hh.1
  have zero (i : U) : z (.inr (i,i)) = 0 := by
    have hh := hz.range (.inr (i,i))
    simp [circuit,low,high] at hh
    exact le_antisymm hh.2 hh.1
  have cons (π : U ⊕ U → ℚ) : net edge z π = 0 := hz.conserved π
  refine ⟨?_,?_,?_,zero⟩
  · intro i
    have he := cons (Sum.elim (fun k => if k = i then 1 else 0) (fun _ => 0))
    rw [net_eq] at he
    apply sub_eq_zero.mp
    simpa [fixed,mul_ite] using he
  · intro j
    have he := cons (Sum.elim (fun _ => 0) (fun k => if k = j then 1 else 0))
    rw [net_eq] at he
    symm
    apply sub_eq_zero.mp
    simpa [fixed,mul_ite] using he
  · intro i j
    by_cases he : i = j
    · subst j; exact Or.inl (zero _)
    have hu := (hz.range (.inr (i,j))).2
    simp [circuit,high,he] at hu
    obtain ⟨k,hk⟩ := hz.integral (.inr (i,j))
    rw [hk] at hu ⊢
    have hn : k ≤ 1 := by exact_mod_cast hu
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp

end ATSP.Runtime.Assignment
