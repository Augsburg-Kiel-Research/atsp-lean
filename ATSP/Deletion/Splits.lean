/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Regions
public import ATSP.Deletion.ScaleTwo

/-! # One split for all the steps assigned to a region

Solve Lemma 1 directly on original arcs. Vertices of child images can
absorb no excess until they become designated. Imposing nonnegative
divergence separately on their constituents is feasible and is stronger
than imposing it only on each image. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Prices
variable {V : Type*} [DecidableEq V] [Fintype V] {B S T W : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y}

theorem Schedule.subset (hf : Schedule x Y S f) (i : Fin n) : S ⊆ (f i).prior := by
  induction hf with
  | done => exact Fin.elim0 i
  | step p _ ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa only [Fin.cons_succ] using p.progress.1.trans (ih i)

theorem Schedule.order (hf : Schedule x Y S f) {i j : Fin n} (hij : i < j) :
    (f i).next ⊆ (f j).prior := by
  induction hf with
  | done => exact Fin.elim0 i
  | step p ht ih =>
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero i) hij)
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ] using ht.subset j
      | succ i => simpa only [Fin.cons_succ] using ih (Fin.succ_lt_succ_iff.mp hij)

def level (W : Finset V) (i : V) : ℕ := if i ∈ W then 1 else 0

theorem support_region (h : System 0 (arcCost c) x Y π)
    (hw : W ∈ retained Y S) :
    Rank.Supports (level W) (W \ S) x := by
  intro i hi
  have he : level W i = 1 := ite_eq_left (mem_sdiff.mp hi).1
  refine ⟨W,fun j hj => ?_,fun j hj => ?_,?_⟩
  · simpa [level] using hj.trans he
  · rw [he,level,ite_eq_left hj]
  rcases mem_retained.mp hw with hh | ⟨R,hp,hn,rfl⟩
  · exact .inl hh
  obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp hn
  exact .inr ⟨h.tight R hp,j,hj,fun hj => (mem_sdiff.mp hj).2 hj'⟩

open scoped Classical
noncomputable def ActiveSet (f : Fin n → Node x Y) (W : Finset V) : Finset V :=
  W.filter fun v => ∃ i, Owner Y (f i).prior (f i).zone W ∧ v ∈ (f i).zone

theorem active_subset {i : Fin n} (ho : Owner Y (f i).prior (f i).zone W) :
    (f i).zone ⊆ ActiveSet f W :=
  fun _ hv => mem_filter.mpr ⟨ho.2.1 hv,i,ho,hv⟩

theorem Schedule.support (hf : Schedule x Y S f) (h : System 0 (arcCost c) x Y π)
    (W : Finset V) : Rank.Supports (level W) (ActiveSet f W) x := by
  classical
  intro v hv
  obtain ⟨_,i,ho,_⟩ := mem_filter.mp hv
  let I := univ.filter (fun k => W ∈ retained Y (f k).prior)
  obtain ⟨k,hk,hmin⟩ := exists_min_image I Fin.val ⟨i,mem_filter.mpr ⟨mem_univ _,ho.1⟩⟩
  have hs : ActiveSet f W ⊆ W \ (f k).prior := by
    intro w hw
    obtain ⟨hw,j,hj,hwj⟩ := mem_filter.mp hw
    have le : k ≤ j := hmin j (mem_filter.mpr ⟨mem_univ _,hj.1⟩)
    have sub : (f k).prior ⊆ (f j).prior := by
      rcases le.eq_or_lt with rfl | lt
      · exact Subset.rfl
      · exact (f k).progress.1.trans (hf.order lt)
    exact mem_sdiff.mpr ⟨hw,fun hu => disjoint_left.mp (f j).block.disjoint hwj (sub hu)⟩
  obtain ⟨L,hl,hr,ht⟩ := support_region h (mem_filter.mp hk).2 v (hs hv)
  refine ⟨L,hl,hr,ht.imp_right ?_⟩
  rintro ⟨ht,i,hi,hn⟩
  exact ⟨ht,i,hi,fun hh => hn (hs hh)⟩

/-- All orientations and every node in the schedule share this family. -/
theorem Schedule.splits (hf : Schedule x Y S f) (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) :
    ∃ φ : Finset V → Amount V, ∀ W,
      Rank.Split (level W) (ActiveSet f W) x (φ W) ∧
      Rank.Split (level W) (ActiveSet f W) (Rank.rev x) (Rank.rev (x - φ W)) := by
  choose φ sp using fun W => Rank.exists_split hx (hf.support h W)
  exact ⟨φ,fun W => ⟨sp W,(sp W).reversed hx⟩⟩

theorem Schedule.mass (hf : Schedule x Y S f) (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (hs : S.Nonempty) :
    ∃ (W : Fin n → Finset V) (φ : Finset V → Amount V) (m : Fin n → BoundaryMass),
      (∀ U, Rank.Split (level U) (ActiveSet f U) x (φ U)) ∧
      ∀ i, Owner Y (f i).prior (f i).zone (W i) ∧
        (m i).d = incoming (φ (W i)) (f i).zone ∧
        (m i).e = outgoing (φ (W i)) (f i).zone ∧
        (m i).revD = incoming (Rank.rev (x - φ (W i))) (f i).zone ∧
        (m i).revE = outgoing (Rank.rev (x - φ (W i))) (f i).zone := by
  choose W hw using fun i => ((f i).block.owner h).exists
  obtain ⟨φ,sp⟩ := hf.splits h hx
  have proper (i : Fin n) : (f i).zone ≠ univ := by
    obtain ⟨v,hv⟩ := hs
    exact fun he => disjoint_left.mp (f i).block.disjoint (he.symm ▸ mem_univ v) (hf.subset i hv)
  refine ⟨W,φ,fun i => boundaryMass (sp (W i)).1 hx (active_subset (hw i))
    (f i).block.inhabited (proper i),fun U => (sp U).1,fun i => ?_⟩
  exact ⟨hw i,rfl,rfl,rfl,rfl⟩

end ATSP.Deletion
