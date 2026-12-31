/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PricePool
public import ATSP.Deletion.Walks

/-! # Evaluating physical tolls and coverage from a compact table

The sums in the mathematical statements range over all shores. The
computation below filters just the at most n² candidates produced by
the height representation. It also works if a candidate has price zero.
-/

@[expose] public section
namespace ATSP.Runtime.Sparse
open Finset Prices Prices.Compact Path Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {B : Finset V} {p : Point V}

def valid (p : Point V) (B : Finset V) :=
  (pool p).filter (fun T => T.Nonempty ∧ Disjoint T B)

def toShore (p : Point V) (B : Finset V) (i : ↥(valid p B)) : Shore B :=
  ⟨i.val,by
    have hi : i.val ∈ (pool p).filter (fun T => T.Nonempty ∧ Disjoint T B) := i.property
    rw [mem_filter] at hi
    exact hi.2⟩

def shores (p : Point V) (B : Finset V) : Finset (Shore B) :=
  (valid p B).attach.image (toShore p B)

theorem count (p : Point V) (B : Finset V) :
    (shores p B).card ≤ Fintype.card V ^ 2 := by
  unfold shores
  refine card_image_le.trans ?_
  rw [card_attach]
  exact (card_le_card (filter_subset _ _)).trans (pool_le p)

theorem present {R : Shore B} (h : prices p B R ≠ 0) : R ∈ shores p B := by
  have he : R.val ∈ valid p B := mem_filter.mpr ⟨priced_mem h,R.property⟩
  unfold shores
  exact mem_image.mpr ⟨⟨R.val,he⟩,mem_attach _ _,rfl⟩

theorem sum (p : Point V) (B : Finset V) (f : Shore B → ℚ → ℚ) (hf : ∀ R, f R 0 = 0) :
    (∑ R ∈ shores p B, f R (prices p B R)) = ∑ R, f R (prices p B R) := by
  apply sum_subset (subset_univ _)
  intro R _ hR
  have h : prices p B R = 0 := Classical.byContradiction fun h => hR (present h)
  rw [h,hf]

def edge (p : Point V) (B : Finset V) (i j : V) :=
  ∑ R ∈ shores p B, prices p B R * (enters R.val (i,j) + enters R.val (j,i)) / 2

def gain (p : Point V) (B S : Finset V) (s : V) (l : List V) :=
  ∑ R ∈ shores p B, (if Disjoint R.val S then prices p B R else 0) * hit R.val s l

def collected (p : Point V) (B S : Finset V) :=
  ∑ R ∈ shores p B, Cover.Marks.met R.val (prices p B R) S

theorem edge_eq (p : Point V) (B : Finset V) : edge p B = toll (prices p B) := by
  funext i j
  exact sum p B (fun R y => y * (enters R.val (i,j) + enters R.val (j,i)) / 2) (by simp)

theorem gain_eq (p : Point V) (B S : Finset V) :
    gain p B S = coverage (residual (prices p B) S) := by
  funext s l
  exact sum p B (fun R y => (if Disjoint R.val S then y else 0) * hit R.val s l) (by simp)

theorem collected_eq (p : Point V) (B : Finset V) : collected p B = paid (prices p B) := by
  funext S
  exact sum p B (fun R y => Cover.Marks.met R.val y S) (by simp [Cover.Marks.met])

end ATSP.Runtime.Sparse
