/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DPLeaves

/-! # Restricting a numbered tour algorithm to arbitrary vertex subsets

The order of the packed vertex list fixes the local numbering of each
subproblem. Both directions of the relabelling preserve every traversal
cost, including loops. -/

set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.DP
open ATSP.Reduction ATSP.Machine

open Cslib.Algorithms.Lean.TSP Turing.MultiTapeTM

abbrev Tours := (m : ℕ) → DirectedMetric (Fin m) → Fin m → List (Fin m)
abbrev TourInput := ℕ × List ℚ × ℕ
abbrev PathInput := ℕ × List ℚ × ℕ × ℕ

def TourTime (tour : Tours) : Prop :=
  ∃ g : TourInput → List ℕ, ComputableInPolyTime g code code ∧
    ∀ (m : ℕ) (c : DirectedMetric (Fin m)) (s : Fin m),
      g (m,MetricTape.entries c,s.val) = (tour m c s).map Fin.val

def TourApprox (α : ℚ) (tour : Tours) : Prop :=
  ∀ (m : ℕ) (c : DirectedMetric (Fin m)) (s : Fin m),
    Hamiltonian s s (tour m c s) ∧ ∀ l, Hamiltonian s s l →
      walkCost c.cost s (tour m c s) s ≤ α * walkCost c.cost s l s

variable {m : ℕ}

def labels (U : Finset (Fin m)) := ordered (label m) U

def number (U : Finset (Fin m)) : Fin (labels U).length ≃ U where
  toFun i := ⟨(labels U).get i,(mem_ordered _ _ _).mp (List.get_mem _ _)⟩
  invFun v := ⟨(labels U).idxOf v.val,
    List.idxOf_lt_length_iff.mpr ((mem_ordered _ _ _).mpr v.property)⟩
  left_inv i := Fin.ext (List.get_idxOf (ordered_nodup (label m) U) i)
  right_inv _ := Subtype.ext (List.idxOf_get _)

def induced (c : DirectedMetric (Fin m)) (U : Finset (Fin m)) :
    DirectedMetric (Fin (labels U).length) where
  cost i j := c.cost ((number U) i).val ((number U) j).val
  nonneg _ _ := c.nonneg _ _
  diag _ := c.diag _
  triangle _ _ _ := c.triangle _ _ _

def restrict (tour : Tours) : Parts := fun _ c U s =>
  (tour _ (induced c U) ((number U).symm s)).map (number U)

theorem transport {V W : Type} (f : V ≃ W) {v : V} {l : List V} (h : Hamiltonian v v l) :
    Hamiltonian (f v) (f v) (l.map f) := by
  have hn : f v ∉ l.map f := by simpa using h.2.2.1
  refine ⟨?_,h.2.1.map f.injective,hn,hn⟩
  intro i hi _
  have hx : f.symm i ≠ v := by
    intro he
    exact hi ((f.apply_symm_apply _).symm.trans (congrArg f he))
  exact List.mem_map.mpr ⟨_,h.1 _ hx hx,f.apply_symm_apply i⟩

theorem induced_cost (c : DirectedMetric (Fin m)) (U : Finset (Fin m))
    (i j : Fin (labels U).length) (l : List (Fin (labels U).length)) :
    walkCost (onPart c U).cost (number U i) (l.map (number U)) (number U j) =
      walkCost (induced c U).cost i l j := by
  induction l generalizing i with
  | nil => rfl
  | cons k ks ih => exact congrArg ((induced c U).cost i k + ·) (ih k)

theorem restrict_spec {tour : Tours} {α : ℚ} (ht : TourApprox α tour)
    (c : DirectedMetric (Fin m)) : Subtour c α (restrict tour m c) := by
  intro U r
  let s := (number U).symm r
  have hr : number U s = r := (number U).apply_symm_apply r
  obtain ⟨h,cost⟩ := ht _ (induced c U) s
  constructor
  · have hh := transport (number U) h
    rw [hr] at hh
    exact hh
  intro l hl
  have hh := cost _ (transport (number U).symm hl)
  rw [← induced_cost,← induced_cost,hr] at hh
  simpa only [restrict,s,List.map_map,Function.comp_def,Equiv.apply_symm_apply,List.map_id']
    using hh

end ATSP.Runtime.DP
