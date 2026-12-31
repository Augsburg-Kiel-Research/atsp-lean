/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Low
public import ATSP.Network.Euler
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Connectivity certificates and lifting (Section 4)

A marked set with no crossing arc is a union of components. In each region
its projection is defined only after checking that every contracted child
has constant membership. Both sides of the cut have to be considered when
proving this. The marks are on true vertices, even at deeper levels. -/

@[expose] public section
namespace ATSP.Attachment
open Finset Network

/-- A stopped subtree or a high gate with a finite family of active children.
The whole induction is for a single fixed marking of the realized graph. -/
inductive Active : Events → Prop
  | low {p : Events} {V : Type} [Fintype V] [DecidableEq V]
      {S : Finset V} {x : Amount V} {F : Forest V} (h : Low p S x F) : Active p
  | high {n : ℕ} {p : Events} {q : Fin n → Events} {f g : Fin n → ℕ}
      (wires : Wiring p q f g) (children : ∀ i, Active (q i)) : Active p

theorem Active.valid {e : Events} (h : Active e) : Valid e := by
  induction h with
  | low h => exact h.valid
  | high w _ ih => exact w.compose ih

/-- A root trace either starts at a seed or passes through a root component.
The two strict orders are checked at each individual intercomponent step. -/
structure RootTrace (visit seed : Prop) (n : ℕ) where
  q : Fin n → Events
  rank : Fin n → ℕ
  order : Fin n → ℕ
  bounded : ∀ i, order i ≤ n
  active : ∀ i, Active (q i)
  start : visit → seed ∨ ∃ i, (q i).met
  lower : ∀ i, (q i).lowerOut → seed ∨ ∃ j,
    (rank i < rank j ∨ rank i = rank j ∧ order i < order j) ∧ (q j).lowerIn
  upper : ∀ i, (q i).upperIn → seed ∨ ∃ j,
    (rank i < rank j ∨ rank i = rank j ∧ order j < order i) ∧ (q j).met

theorem RootTrace.sound {v s : Prop} {n : ℕ} (h : RootTrace v s n) (hv : v) : s :=
  (h.start hv).elim id (roots (fun i => (h.active i).valid)
    h.rank h.order n h.bounded s h.lower h.upper)

variable {V : Type*} [DecidableEq V] [Fintype V]

def met (S W : Finset V) : Prop := ∃ i ∈ W, i ∈ S

def Uniform (S W : Finset V) : Prop := ∀ i ∈ W, ∀ j ∈ W, i ∈ S → j ∈ S

omit [DecidableEq V] [Fintype V] in
theorem Uniform.lift {S W Z : Finset V} (h : Uniform S Z)
    (toSeed : met S W → met S Z)
    (outside : (∃ i ∈ W, i ∉ S) → ∃ i ∈ Z, i ∉ S) : Uniform S W := by
  intro i hi j hj hsi
  by_contra hsj
  obtain ⟨a,ha,hs⟩ := toSeed ⟨i,hi,hsi⟩
  obtain ⟨b,hb,hn⟩ := outside ⟨j,hj,hsj⟩
  exact hn (h _ ha _ hb hs)

theorem uniform_of_seed {S W Z : Finset V} (h : Uniform S Z)
    (toSeed : met S W → met S Z)
    (outside : met (univ \ S) W → met (univ \ S) Z) : Uniform S W := by
  apply h.lift toSeed
  rintro ⟨i,hi,hsi⟩
  obtain ⟨a,ha,h₁⟩ := outside ⟨i,hi,mem_sdiff.mpr ⟨mem_univ _,hsi⟩⟩
  exact ⟨a,ha,(mem_sdiff.mp h₁).2⟩

/-- Each child receives the vertices at which its image was visited by
one realized parent walk. All these vertices agree on the marking.
The child recursion and the active-node recursion are independent. -/
inductive Expansion (S : Finset V) : Finset V → Finset V → Prop
  | layer {W Z : Finset V} {k : ℕ} {child seed : Fin k → Finset V}
      (visits : ∀ i, Uniform S (seed i))
      (children : ∀ i, Expansion S (child i) (seed i))
      (localTrace : (∀ i, Uniform S (child i)) → ∀ A, A = S ∨ A = univ \ S →
        ∃ n, Nonempty (RootTrace (met A W) (met A Z) n)) : Expansion S W Z

theorem Expansion.lift {S W Z : Finset V} (h : Expansion S W Z) :
    Uniform S Z → Uniform S W := by
  induction h with
  | layer visits _ localTrace ih =>
    intro hZ
    have H := localTrace (fun i => ih i (visits i))
    obtain ⟨_,⟨a⟩⟩ := H S (.inl rfl)
    obtain ⟨_,⟨b⟩⟩ := H (univ \ S) (.inr rfl)
    exact uniform_of_seed hZ a.sound b.sound

/-- The conditional interface needed from a gate construction. -/
def Layered (x : Amount V) (Z : Finset V) : Prop :=
  ∀ S : Finset V, Closed x S → Uniform S Z ∧ Expansion S univ Z

theorem closed_of_no_entry {x : Amount V} {S : Finset V} (hn : ∀ a, 0 ≤ x a)
    (ho : outgoing x S = 0) (hi : incoming x S = 0) : Closed x S := by
  intro i j he
  constructor
  · intro hm
    by_contra h
    have pos : 0 < outgoing x S :=
      he.trans_le ((single_le_sum (f := fun u => x (i,u)) (fun _ _ => hn _)
        (mem_sdiff.mpr ⟨mem_univ _,h⟩)).trans
        (single_le_sum (f := fun v => ∑ u ∈ univ \ S, x (v,u))
         (fun _ _ => sum_nonneg fun _ _ => hn _) hm))
    exact pos.ne' ho
  · intro hm
    by_contra h
    have pos : 0 < incoming x S :=
      he.trans_le ((single_le_sum (f := fun u => x (u,j)) (fun _ _ => hn _)
        (mem_sdiff.mpr ⟨mem_univ _,h⟩)).trans
        (single_le_sum (f := fun v => ∑ u ∈ univ \ S, x (u,v))
         (fun _ _ => sum_nonneg fun _ _ => hn _) hm))
    exact pos.ne' hi

theorem Layered.hamiltonian {x : Amount V} {Z : Finset V} (h : Layered x Z)
    {s t : V} (hm : Multiplicities x) (hb : Boundary s t x) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ c : DirectedMetric V,
      Cslib.Algorithms.Lean.TSP.walkCost c.cost s ys t ≤ price c.cost x := by
  have hv : ∀ i : V, i ∈ (univ : Finset V).toList := fun i => mem_toList.mpr (mem_univ i)
  apply EulerWalk.hamiltonian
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

end ATSP.Attachment
