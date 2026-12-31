/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.RankFlow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The initial split of a quotient circulation

Lemma 1 of Hexagon 2612.12539v1. Each occupied rank needs one tight
supporting shore. Neither strict nesting of those shores nor unique
membership of the seed in a shore is required.
-/

@[expose] public section
namespace ATSP.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At each undesignated real vertex, its last shore contains its whole
rank, contains no lower vertex, and is either the whole quotient or a
tight shore with a vertex outside the undesignated set. -/
def Supports (rank : V → ℕ) (N : Finset V) (x : Amount V) : Prop :=
  ∀ i ∈ N, ∃ L : Finset V,
    (∀ j, rank j = rank i → j ∈ L) ∧ (∀ j ∈ L, rank i ≤ rank j) ∧
    (L = univ ∨ incoming x L = 1 ∧ ∃ j ∈ L, j ∉ N)

/-- Last membership in a list of shores indexed from zero gives a
supporting shore at every undesignated vertex. -/
theorem supports_of_last {rank : V → ℕ} {N : Finset V} {x : Amount V}
    (L : ℕ → Finset V) (root : L 0 = univ)
    (last : ∀ i, i ∈ L (rank i)) (maximal : ∀ r, ∀ i ∈ L r, r ≤ rank i)
    (tight : ∀ r, 0 < r → (L r).Nonempty →
      incoming x (L r) = 1 ∧ ∃ j ∈ L r, j ∉ N) : Supports rank N x := by
  intro i _
  refine ⟨L (rank i), fun j hj => hj ▸ last j, maximal _, ?_⟩
  by_cases h : rank i = 0
  · exact Or.inl (h.symm ▸ root)
  · exact Or.inr (tight _ (Nat.pos_of_ne_zero h) ⟨i, last i⟩)

/-- The lower part of the split. Its complement `x - φ` is the upper part. -/
structure Split (rank : V → ℕ) (N : Finset V) (x φ : Amount V) : Prop where
  nonneg : ∀ e, 0 ≤ φ e
  le : ∀ e, φ e ≤ x e
  increasing : ∀ i j, rank i < rank j → φ (i,j) = x (i,j)
  decreasing : ∀ i j, rank j < rank i → φ (i,j) = 0
  divergence : ∀ i ∈ N, 0 ≤ div φ i

/-- The part forced into the lower layer. -/
def up (rank : V → ℕ) (x : Amount V) : Amount V :=
  fun e => if rank e.1 < rank e.2 then x e else 0

/-- Capacities for routing within each rank. -/
def withinRank (rank : V → ℕ) (x : Amount V) : Amount V :=
  fun e => if rank e.1 = rank e.2 then x e else 0

/-- Remove a subset from a shore without decreasing its incoming capacity.
The original inflow to the subset from outside the shore can leave the
subset for the remainder of the shore. -/
theorem shore_exchange {x : Amount V} {L X : Finset V} (h : X ⊆ L)
    (hc : incoming x L ≤ incoming x (L \ X)) :
    ∑ i ∈ X, ∑ j ∈ univ \ L, x (j,i) ≤ ∑ i ∈ X, ∑ j ∈ L \ X, x (i,j) := by
  have he : univ \ (L \ X) = (univ \ L) ∪ X := by
    ext j
    by_cases hj : j ∈ X
    · simp [hj]
    · simp [hj]
  have hd : Disjoint (univ \ L) X :=
    disjoint_left.mpr fun _ hj hx => (mem_sdiff.mp hj).2 (h hx)
  unfold incoming at hc
  rw [← sum_sdiff h, he] at hc
  simp only [sum_union hd, sum_add_distrib] at hc
  rw [sum_comm (s := X) (t := L \ X)]
  exact le_of_add_le_add_left hc

/-- Cut inequality for the auxiliary flow attached to one rank. -/
theorem supply_cut {rank : V → ℕ} {N : Finset V} {x : Amount V}
    (hx : TourFeasible x) (hs : Supports rank N x) (r : ℕ) (X : Finset V)
    (hX : X ⊆ N.filter (fun i => rank i = r)) :
    (∑ i ∈ X, ∑ j, up rank x (j,i)) ≤
      (∑ i ∈ X, ∑ j, up rank x (i,j)) + outgoing (withinRank rank x) X := by
  by_cases h : X.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp [outgoing]
  obtain ⟨v,hv⟩ := h
  have hn {i} (hi : i ∈ X) := (mem_filter.mp (hX hi)).1
  have hr {i} (hi : i ∈ X) : rank i = r := (mem_filter.mp (hX hi)).2
  obtain ⟨L, member, lower, ht⟩ := hs v (hn hv)
  rw [hr hv] at member lower
  have hl : X ⊆ L := fun i hi => member i (hr hi)
  have hc : incoming x L ≤ incoming x (L \ X) := by
    rcases ht with e | ⟨e,j,hj,nj⟩
    · rw [e]
      have hzero : incoming x univ = 0 := by simp [incoming]
      rw [hzero]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hx.nonneg _
    · rw [e]
      refine hx.cut _ ⟨j,mem_sdiff.mpr ⟨hj,fun hj' => nj (hn hj')⟩⟩ ?_
      intro he
      have hh : v ∈ L \ X := he.symm ▸ mem_univ _
      exact (mem_sdiff.mp hh).2 hv
  calc
    _ ≤ ∑ i ∈ X, ∑ j ∈ univ \ L, x (j,i) := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_sdiff (subset_univ L) (f := fun j => up rank x (j,i))]
      have hz : ∑ j ∈ L, up rank x (j,i) = 0 := by
        apply sum_eq_zero
        intro j hj
        simp [up, hr hi, not_lt.mpr (lower j hj)]
      rw [hz, add_zero]
      refine sum_le_sum fun j _ => ?_
      unfold up
      split <;> first | exact le_rfl | exact hx.nonneg _
    _ ≤ ∑ i ∈ X, ∑ j ∈ L \ X, x (i,j) := shore_exchange hl hc
    _ ≤ _ := by
      rw [outgoing, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have sub : L \ X ⊆ univ \ X :=
        fun _ hj => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩
      have nz (e) : 0 ≤ up rank x e := by
        unfold up
        split <;> first | exact hx.nonneg _ | exact le_rfl
      have nz' (e) : 0 ≤ withinRank rank x e := by
        unfold withinRank
        split <;> first | exact hx.nonneg _ | exact le_rfl
      refine le_trans ?_ (add_le_add
        (sum_le_sum_of_subset_of_nonneg (subset_univ (L \ X)) (fun j _ _ => nz (i,j)))
        (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nz' (i,j))))
      rw [← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      rcases (lower j (mem_sdiff.mp hj).1).eq_or_lt with he|hlt
      · simp [up, withinRank, hr hi, he]
      · simp [up, withinRank, hr hi, hlt, hlt.ne]

/-- Lemma 1. Combine one rational flow per rank. Each local arc is read
from the table of its tail, which is also the table of its head. -/
theorem exists_split {rank : V → ℕ} {N : Finset V} {x : Amount V}
    (hx : TourFeasible x) (hs : Supports rank N x) :
    ∃ φ : Amount V, Split rank N x φ := by
  let a (i : V) := ∑ j, up rank x (j,i)
  let b (i : V) := ∑ j, up rank x (i,j)
  have hn (e) : 0 ≤ up rank x e := by
    unfold up
    split <;> first | exact hx.nonneg _ | exact le_rfl
  have hw (e) : 0 ≤ withinRank rank x e := by
    unfold withinRank
    split <;> first | exact hx.nonneg _ | exact le_rfl
  have ha (i) : 0 ≤ a i := sum_nonneg fun j _ => hn _
  have hb (i) : 0 ≤ b i := sum_nonneg fun j _ => hn _
  choose f hf he using fun r => route (withinRank rank x) a b
    (N.filter fun i => rank i = r) hw ha hb (supply_cut hx hs r)
  have hz (r : ℕ) {i j : V} (hne : rank i ≠ rank j) : f r (i,j) = 0 := by
    apply le_antisymm _ (hf r (i,j)).1
    simpa [withinRank, hne] using (hf r (i,j)).2
  let φ : Amount V := fun e => up rank x e + f (rank e.1) e
  refine ⟨φ, fun e => add_nonneg (hn _) (hf _ _).1, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩
    by_cases h : rank i = rank j
    · simpa [φ, up, withinRank, h] using (hf (rank j) (i,j)).2
    · simp only [φ, hz _ h, add_zero, up]
      split <;> first | exact le_rfl | exact hx.nonneg _
  · intro i j h
    simp [φ, up, h, hz _ h.ne]
  · intro i j h
    simp [φ, up, not_lt.mpr h.le, hz _ h.ne']
  · intro i hi
    have incoming_table (j : V) : f (rank j) (j,i) = f (rank i) (j,i) := by
      by_cases h : rank j = rank i
      · rw [h]
      · rw [hz _ h, hz _ h]
    have h := he (rank i) i (mem_filter.mpr ⟨hi,rfl⟩)
    simp only [a, b, div] at h
    simp only [div, φ, incoming_table, sum_add_distrib]
    linarith

/-- Reverse every arc, keeping the same endpoint set. -/
def rev (x : Amount V) : Amount V := fun e => x (e.2,e.1)

omit [Fintype V] [DecidableEq V] in
theorem rev_rev (x : Amount V) : rev (rev x) = x := rfl

theorem rev_feasible {x : Amount V} (hx : TourFeasible x) : TourFeasible (rev x) := by
  refine ⟨fun e => hx.nonneg _, hx.diag, fun i => ?_, fun S hS hs => ?_⟩
  · exact sub_eq_zero.mpr (sub_eq_zero.mp (hx.balance i)).symm
  · change 1 ≤ outgoing x S
    rw [cut_balance hx.balance]
    exact hx.cut S hS hs

variable {rank : V → ℕ} {N : Finset V} {x φ : Amount V}

/-- Complementary reversal preserves the lower-layer requirements. -/
theorem Split.reversed (sp : Split rank N x φ) (hx : TourFeasible x) :
    Split rank N (rev x) (rev (x - φ)) := by
  refine ⟨fun e => sub_nonneg.mpr (sp.le _),
    fun e => sub_le_self _ (sp.nonneg _), ?_, ?_, ?_⟩
  · intro i j h
    simp [rev, sp.decreasing j i h]
  · intro i j h
    simp [rev, sp.increasing j i h]
  · intro i hi
    have h := sp.divergence i hi
    have h' := hx.balance i
    unfold div at h h'
    simp only [div, rev, Pi.sub_apply, sum_sub_distrib]
    linarith

/-- Every deletion node has at least as much lower outflow as inflow. -/
theorem Split.input_le_exit (sp : Split rank N x φ) {T : Finset V} (ht : T ⊆ N) :
    incoming φ T ≤ outgoing φ T := by
  rw [← sub_nonneg, ← sum_div]
  exact sum_nonneg fun i hi => sp.divergence i (ht hi)

/-- The reversed lower exit mass is the original upper input mass. -/
theorem reverse_exit (x φ : Amount V) (T : Finset V) :
    outgoing (rev (x - φ)) T = incoming x T - incoming φ T := by
  simp only [outgoing, rev, Pi.sub_apply, sum_sub_distrib, incoming]

/-- At scale two at most one orientation can use optional passages at a node. -/
theorem Split.exit_sum (sp : Split rank N x φ) (hx : TourFeasible x)
    {T : Finset V} (ht : T ⊆ N) (hne : T.Nonempty) (hp : T ≠ univ) :
    1 ≤ outgoing φ T + outgoing (rev (x - φ)) T := by
  rw [reverse_exit]
  linarith [sp.input_le_exit ht, hx.cut T hne hp]

theorem Split.half_exit (sp : Split rank N x φ) (hx : TourFeasible x)
    {T : Finset V} (ht : T ⊆ N) (hne : T.Nonempty) (hp : T ≠ univ) :
    1/2 ≤ outgoing φ T ∨ 1/2 ≤ outgoing (rev (x - φ)) T := by
  by_cases h : 1/2 ≤ outgoing φ T
  · exact Or.inl h
  · exact Or.inr (by linarith [sp.exit_sum hx ht hne hp])

end ATSP.Rank
