/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Normalize
public import ATSP.Runtime.Block
public import ATSP.Deletion.Walks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Computing the middle walk of a deletion block

Enumerate the positive shores from pairs of vertices, retaining only those
disjoint from the previous visits. Duplicate levels are harmless. The walk
is normalized with respect to at most the square of the list length many
shores and uses fewer arcs than there are vertices.
-/

@[expose] public section
namespace ATSP.Runtime.Paths
open Finset Path Network Prices Prices.Compact Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {x : Amount V}
    {B D S T : Finset V} {s t : V} {p : Point V} {L : List V}
    {π : V → ℚ} {c : DirectedMetric V}

/-- Ordered enumeration, without taking a list representative of a finite set. -/
def positiveList (L : List V) (p : Point V) (B : Finset V) :=
  let A := Reach.active p B
  ((L.product L).map fun q => layer p q.1 (p.height q.1 q.2)).filter fun U => decide (U ∈ A)

theorem positiveList_mem (full : ∀ i, i ∈ L) :
    T ∈ positiveList L p B ↔ ∃ R : Shore B, R.val = T ∧ 0 < prices p B R := by
  simp only [positiveList,List.mem_filter,decide_eq_true_eq]
  rw [← (Reach.active_spec p B).2 T]
  refine ⟨And.right,fun ht => ⟨?_,ht⟩⟩
  have hp : T ∈ pool p := (mem_filter.mp ht).1
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hp
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
  obtain ⟨hd,hpos⟩ := mem_filter.mp hd
  obtain ⟨v,_,rfl⟩ := mem_image.mp ((mem_insert.mp hd).resolve_left hpos.ne')
  exact List.mem_map.mpr ⟨(u,v),List.mem_product.mpr ⟨full u,full v⟩,rfl⟩

def remaining (L : List V) (p : Point V) (B S : Finset V) :=
  (positiveList L p B).filter fun U => decide (Disjoint U S)

theorem remaining_count (L : List V) (p : Point V) (B S : Finset V) :
    (remaining L p B S).length ≤ L.length * L.length := by
  unfold remaining positiveList
  refine (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans_eq ?_)
  rw [List.length_map]
  exact List.length_product L L

theorem remaining_mem (full : ∀ i, i ∈ L) :
    T ∈ remaining L p B S ↔ ∃ R : Shore B, R.val = T ∧ 0 < residual (prices p B) S R := by
  simp only [remaining,List.mem_filter,decide_eq_true_eq,positiveList_mem full,residual_pos]
  constructor
  · rintro ⟨⟨R,rfl,hp⟩,hd⟩
    exact ⟨R,rfl,hp,hd⟩
  · rintro ⟨R,rfl,hp,hd⟩
    exact ⟨⟨R,rfl,hp⟩,hd⟩

def interval (L : List V) (x : Amount V) (p : Point V) (B S D : Finset V) (s t : V) :=
  normalize L x D (remaining L p B S) s ((shortest L x D (fun _ _ => 0) s t).getD [])

theorem interval_spec (full : ∀ i, i ∈ L) (ht : Block x (prices p B) S D)
    (h : Prices.System 0 (Prices.arcCost c) x (prices p B) π) (hi : s ∈ D) (hj : t ∈ D) :
    let l := interval L x p B S D s t
    Route x D s t l ∧ (s :: l).Nodup ∧
      (∀ R, 0 < residual (prices p B) S R → Once R.val s l) ∧
      charge (Path.toll (prices p B)) s l ≤ coverage (residual (prices p B) S) s l := by
  let A := remaining L p B S
  have pos (U) (hu : U ∈ A) :
      ∃ R : Shore B, R.val = U ∧ 0 < prices p B R ∧ Disjoint R.val S := by
    obtain ⟨R,rfl,hr⟩ := (remaining_mem full).mp hu
    exact ⟨R,rfl,residual_pos.mp hr⟩
  have lam : ∀ U ∈ A, ∀ T ∈ A, Disjoint U T ∨ U ⊆ T ∨ T ⊆ U := by
    intro U hu T ht
    obtain ⟨R,rfl,hr,_⟩ := pos U hu
    obtain ⟨Q,rfl,hq,_⟩ := pos T ht
    exact h.laminar R Q hr hq
  have strong : ∀ U ∈ A, Strong x U := by
    intro U hu
    obtain ⟨R,rfl,hr,_⟩ := pos U hu
    exact h.strong R hr
  have allow : ∀ U ∈ A, Disjoint D U ∨ U ⊆ D ∨ D ⊆ U := by
    intro U hu
    obtain ⟨R,rfl,hr,hd⟩ := pos U hu
    exact or_iff_not_imp_left.mpr fun hn => .inl (ht.whole h hr hd hn)
  obtain ⟨m,he,hm,_⟩ := zero_path full ht.strong hi hj
  simp only [interval,he,Option.getD_some]
  obtain ⟨hl,nd,_,ho⟩ := normalize_spec full lam strong allow hm
  have once (R) (hr : 0 < residual (prices p B) S R) :=
    ho R.val ((remaining_mem full).mpr ⟨R,rfl,hr⟩)
  refine ⟨hl,nd,once,?_⟩
  have hp (v : V) : 0 ≤ halfPrice (residual (prices p B) S) v := by
    apply sum_nonneg
    intro R _
    split
    · exact div_nonneg (residual_nonneg h.nonneg _ R) (by decide)
    · exact le_rfl
  change charge _ _ (normalize L x D A s m) ≤ coverage _ _ (normalize L x D A s m)
  rw [ht.toCell.walk h.nonneg hl,coverage_eq _ hl.walk once (residual_nonneg h.nonneg S)]
  exact (le_add_of_nonneg_right (hp s)).trans (le_add_of_nonneg_right (hp t))

theorem interval_length (full : ∀ i, i ∈ L) (ht : Block x (prices p B) S D)
    (h : Prices.System 0 (Prices.arcCost c) x (prices p B) π) (hi : s ∈ D) (hj : t ∈ D) :
    (interval L x p B S D s t).length < Fintype.card V :=
  (interval_spec full ht h hi hj).2.1.length_le_card

end ATSP.Runtime.Paths
