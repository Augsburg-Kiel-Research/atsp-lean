/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Reduction.Transfer

/-! # Supplying the reduction oracle from metric tours on subtypes -/

@[expose] public section
namespace ATSP.Reduction

open Cslib.Algorithms.Lean.TSP

variable {V : Type*}

def onPart (c : DirectedMetric V) (U : Finset V) : DirectedMetric U where
  cost i j := c.cost i.val j.val
  nonneg i j := c.nonneg i.val j.val
  diag i := c.diag i.val
  triangle i j k := c.triangle i.val j.val k.val

def Subtour (c : DirectedMetric V) (α : ℚ) (solve : (U : Finset V) → U → List U) : Prop :=
  ∀ U : Finset V, ∀ s : U, Hamiltonian s s (solve U s) ∧
    ∀ ys, Hamiltonian s s ys →
      walkCost (onPart c U).cost s (solve U s) s ≤ α*walkCost (onPart c U).cost s ys s

variable {c : DirectedMetric V} {U : Finset V} {α : ℚ}

theorem subtype_cost (c : DirectedMetric V) (s t : U) (l : List U) :
    walkCost (onPart c U).cost s l t = walkCost c.cost s.val (l.map Subtype.val) t.val := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact congrArg (c.cost s.val i.val + ·) (ih i)

theorem lift_list {xs : List V} (h : ∀ i ∈ xs, i ∈ U) :
    ∃ ys : List U, ys.map Subtype.val = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨ys,rfl⟩ := ih h.2
    exact ⟨⟨i,h.1⟩::ys,rfl⟩

variable [DecidableEq V]

def embed (solve : (U : Finset V) → U → List U) (U : Finset V) (s : V) :=
  if h : s ∈ U then (solve U ⟨s,h⟩).map Subtype.val else []

theorem Subtour.oracle {solve : (U : Finset V) → U → List U} (hs : Subtour c α solve)
    (ha : 0 ≤ α) : TourOracle c α (embed solve) := by
  intro U r hr
  let s : U := ⟨r,hr⟩
  obtain ⟨hw,hb⟩ := hs U s
  rw [embed,dite_eq_left hr]
  constructor
  · intro i hi
    by_cases h : i = r
    · exact List.mem_cons.mpr (Or.inl h)
    have hne : (⟨i,hi⟩ : U) ≠ s := fun he => h (congrArg Subtype.val he)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hw.1 _ hne hne,rfl⟩)
  · intro xs hx hu
    obtain ⟨ys,rfl⟩ := lift_list hu
    have hh : Spans s s ys := by
      intro i hi _
      have hr' : i.val ≠ r := fun he => hi (Subtype.ext he)
      obtain ⟨j,hj,he⟩ := List.mem_map.mp ((List.mem_cons.mp (hx i.val i.property)).resolve_left hr')
      exact (show j = i from Subtype.ext he) ▸ hj
    obtain ⟨hm,hc⟩ := shortcut_spec (onPart c U) hh
    have he := (hb _ hm).trans (mul_le_mul_of_nonneg_left hc ha)
    rw [subtype_cost,subtype_cost] at he
    exact he

end ATSP.Reduction
