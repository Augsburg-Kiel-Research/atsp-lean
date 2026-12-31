/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Control

/-! # Selecting the split before choosing a middle walk

As soon as a region is opened we choose a split on the vertices not
yet visited. This choice extends to the rest of the schedule, even if
the middle walks themselves depend on the split. Both orientations
participate in the test for the first potentially low node.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y}

def High (x φ : Amount V) (T : Finset V) : Prop :=
  1/2 ≤ outgoing φ T ∧ 1/2 ≤ outgoing (rev (x - φ)) T

def Clear (F : Control f S) (i : Fin n) : Prop :=
  ∀ j, F.Above j i → High x (F.lower j) (f j).zone

def Ready (x : Amount V) (Y : Shore B → ℚ) (S : Finset V) (φ : Finset V → Amount V) : Prop :=
  ∀ W ∈ retained Y S, Split (level W) (W \ S) x (φ W)

theorem ready (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (S : Finset V) :
    ∃ φ, Ready x Y S φ := by
  classical
  have ex (W : Finset V) : ∃ q, W ∈ retained Y S → Split (level W) (W \ S) x q := by
    by_cases hw : W ∈ retained Y S
    · obtain ⟨q,hq⟩ := exists_split hx (support_region h hw)
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun h => False.elim (hw h)⟩
  choose q hq using ex
  exact ⟨q,hq⟩

theorem Ready.extend {φ : Finset V → Amount V} (hr : Ready x Y S φ)
    (h : System 0 (arcCost c) x Y π) (hx : TourFeasible x) (hs : S ⊆ T) :
    ∃ ψ, Ready x Y T ψ ∧ ∀ W ∈ retained Y S, ψ W = φ W := by
  classical
  obtain ⟨p,hp⟩ := ready h hx T
  refine ⟨fun W => if W ∈ retained Y S then φ W else p W,?_,fun W hw => ite_eq_left hw⟩
  intro W hw
  dsimp only
  split
  next h' =>
    have sp := hr W h'
    exact ⟨sp.nonneg,sp.le,sp.increasing,sp.decreasing,fun i hi =>
      sp.divergence i (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun v => (mem_sdiff.mp hi).2 (hs v)⟩)⟩
  next => exact hp W hw

namespace History

variable {p : Node x Y} {W : Finset V} (hs : p.prior.Nonempty)
    (ho : Owner Y p.prior p.zone W) (F : Control f p.next) (hr : Ready x Y p.prior F.φ)

def prepend (hs : p.prior.Nonempty) (ho : Owner Y p.prior p.zone W)
    (F : Control f p.next) (hr : Ready x Y p.prior F.φ) : Control (Fin.cons p f) p.prior where
  schedule := .step p F.schedule
  nonempty := hs
  feasible := F.feasible
  W := Fin.cons W F.W
  owner := by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero]
    | succ i => simpa only [Fin.cons_succ] using F.owner i
  φ := F.φ
  split := by
    classical
    intro D
    have sp := F.split D
    refine ⟨sp.nonneg,sp.le,sp.increasing,sp.decreasing,?_⟩
    intro v hv
    obtain ⟨hd,i,hi,hv⟩ := mem_filter.mp hv
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero] at hi hv
      exact (hr D hi.1).divergence v (mem_sdiff.mpr ⟨hd,disjoint_left.mp p.block.disjoint hv⟩)
    | succ i =>
      rw [Fin.cons_succ] at hi hv
      exact sp.divergence v (mem_filter.mpr ⟨hd,i,hi,hv⟩)

theorem clear_zero : Clear (prepend hs ho F hr) 0 :=
  fun i hi => False.elim (Fin.not_lt_zero i hi.1)

theorem clear_succ (i : Fin n) :
    Clear (prepend hs ho F hr) i.succ ↔
      (W = F.W i → (f i).zone ⊆ p.zone → High x (F.φ W) p.zone) ∧ Clear F i := by
  have hz : (prepend hs ho F hr).Above 0 i.succ ↔ W = F.W i ∧ (f i).zone ⊆ p.zone := by
    simp only [Control.Above,prepend,Fin.cons_zero,Fin.cons_succ,Fin.succ_pos,true_and]
  have hi (j : Fin n) : (prepend hs ho F hr).Above j.succ i.succ ↔ F.Above j i := by
    simp only [Control.Above,prepend,Fin.cons_succ,Fin.succ_lt_succ_iff]
  constructor
  · intro h
    refine ⟨fun eq sub => ?_,fun j hj => ?_⟩
    · simpa only [Control.lower,prepend,Fin.cons_zero] using h 0 (hz.mpr ⟨eq,sub⟩)
    · simpa only [Control.lower,prepend,Fin.cons_succ] using h _ ((hi j).mpr hj)
  · rintro ⟨hh,h⟩ j hj
    cases j using Fin.cases with
    | zero =>
      obtain ⟨eq,sub⟩ := hz.mp hj
      simpa only [Control.lower,prepend,Fin.cons_zero] using hh eq sub
    | succ j =>
      simpa only [Control.lower,prepend,Fin.cons_succ] using h j ((hi j).mp hj)

end History
end ATSP.Local
