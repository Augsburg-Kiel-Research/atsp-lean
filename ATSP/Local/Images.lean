/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Lists
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Image distances for the proof of (18)

Work directly with the original vertices. A path is charged once per
maximal noncentral image. Restrict its admissibility only on central cuts.
Repairing the remaining cuts cannot increase the charge. The resulting
distances are constant on each maximal image.
-/

@[expose] public section
namespace ATSP.Local
open Finset Path Network Prices

variable {V : Type*} [DecidableEq V] {T R : Finset V} {v i j s : V}
    {x : Amount V} {A : Finset (Finset V)} {l : List V}

def images (A : Finset (Finset V)) (v : V) :=
  (remote A v).filter fun M => ∀ R ∈ remote A v, Disjoint R M ∨ R ⊆ M

abbrev Image (A : Finset (Finset V)) (v : V) := ↥(images A v)

theorem mem_images : R ∈ images A v ↔ R ∈ remote A v ∧ Outer (remote A v) R := by
  simp [images,Outer]

namespace Image

theorem mem (M : Image A v) : M.val ∈ remote A v := (mem_images.mp M.property).1

theorem priced (M : Image A v) : M.val ∈ A := (mem_filter.mp M.mem).1

theorem misses (M : Image A v) : v ∉ M.val := (mem_filter.mp M.mem).2

theorem outer (M : Image A v) : Outer (remote A v) M.val := (mem_images.mp M.property).2

theorem disjoint {M N : Image A v} (h : M ≠ N) : Disjoint M.val N.val := by
  rcases N.outer _ M.mem with d | a
  · exact d
  rcases M.outer _ N.mem with d | b
  · exact d.symm
  exact (h (Subtype.ext (Subset.antisymm a b))).elim

end Image

theorem image_exists (h : Shores x T A) (hr : R ∈ remote A v) :
    ∃ M : Image A v, R ⊆ M.val := by
  obtain ⟨M,hm,sub,ho⟩ := (h.remote v).maximal hr
  exact ⟨⟨M,mem_images.mpr ⟨hm,ho⟩⟩,sub⟩

def cost (W : Image A v → ℚ) (s : V) (l : List V) : ℚ :=
  ∑ M, W M * hit M.val s l

structure Admissible (x : Amount V) (T : Finset V) (v : V) (A : Finset (Finset V))
    (s : V) (l : List V) : Prop where
  route : Route x T s v l
  central : ∀ R ∈ A, v ∈ R → Once R s l

structure Legal (x : Amount V) (T : Finset V) (v : V) (A : Finset (Finset V))
    (s : V) (l : List V) : Prop where
  route : Route x T s v l
  simple : (s :: l).Nodup
  once : ∀ R ∈ A, Once R s l

theorem Legal.admissible (p : Legal x T v A s l) : Admissible x T v A s l :=
  ⟨p.route,fun R hr _ => p.once R hr⟩

variable {W : Image A v → ℚ}

theorem improve (h : Shores x T A) (hw : ∀ M, 0 ≤ W M) (p : Admissible x T v A s l) :
    ∃ m, Legal x T v A s m ∧ cost W s m ≤ cost W s l := by
  obtain ⟨q,hq,nd,once,le⟩ := repair (h.remote v) p.route
  refine ⟨q,⟨hq,nd,fun R hr => ?_⟩,?_⟩
  · by_cases hv : v ∈ R
    · exact (le _ (h.central hr hv)).trans (p.central R hr hv)
    exact once _ (mem_filter.mpr ⟨hr,hv⟩)
  · refine sum_le_sum fun M _ => mul_le_mul_of_nonneg_left ?_ (hw M)
    by_cases hd : Disjoint (s :: l).toFinset M.val
    swap
    · rw [hit,hit,ite_eq_right hd]
      exact hit_le _ _ _
    have ho : Once M.val s l := by
      have hh := entries_zero (D := (s :: l).toFinset)
        (show Route x (s :: l).toFinset s v l from
          ⟨p.route.walk,fun _ hi => List.mem_toFinset.mpr hi⟩) (.inl hd)
      unfold Once
      rw [hh]
      split <;> simp
    rw [hit_eq (once _ M.mem),hit_eq ho]
    exact add_le_add_right (le _ M.outer) _

/-- A column for each possible true starting point. -/
structure Dist (x : Amount V) (T : Finset V) (v : V) (A : Finset (Finset V))
    (W : Image A v → ℚ) where
  d : V → ℚ
  witness : ∀ s ∈ T, ∃ l, Legal x T v A s l ∧ cost W s l = d s
  lower : ∀ s l, Admissible x T v A s l → d s ≤ cost W s l

theorem distances (h : Shores x T A) (strong : Strong x T) (hv : v ∈ T)
    (hw : ∀ M, 0 ≤ W M) : Nonempty (Dist x T v A W) := by
  classical
  have ex (s : V) : ∃ d : ℚ, (s ∈ T → ∃ l, Legal x T v A s l ∧ cost W s l = d) ∧
      ∀ l, Admissible x T v A s l → d ≤ cost W s l := by
    by_cases hs : s ∈ T
    swap
    · exact ⟨0,fun h => (hs h).elim,fun _ p => (hs p.route.start).elim⟩
    obtain ⟨l,hl⟩ := route_of_reach hs (strong _ hs _ hv)
    obtain ⟨m,hm,nd,once,_⟩ := repair h hl
    let mask (r : List V) := univ.filter (fun M : Image A v =>
      ¬Disjoint (s :: r).toFinset M.val)
    let choices := univ.filter fun F : Finset (Image A v) => ∃ r, Legal x T v A s r ∧ mask r = F
    have mem (r) (g : Legal x T v A s r) : mask r ∈ choices :=
      mem_filter.mpr ⟨mem_univ _,r,g,rfl⟩
    let value (F : Finset (Image A v)) := ∑ M ∈ F, W M
    have eq (r) : value (mask r) = cost W s r := by
      simp only [value,mask,sum_filter,cost,hit,mul_ite,mul_zero,mul_one,ite_not]
    obtain ⟨F,hF,hmin⟩ := exists_min_image choices value ⟨mask m,mem m ⟨hm,nd,once⟩⟩
    obtain ⟨u,hu,rfl⟩ := (mem_filter.mp hF).2
    refine ⟨_,fun _ => ⟨u,hu,(eq u).symm⟩,fun r hr => ?_⟩
    obtain ⟨z,hz,hcost⟩ := improve h hw hr
    exact (hmin _ (mem z hz)).trans ((eq z).le.trans hcost)
  choose d witness lower using ex
  exact ⟨⟨d,witness,lower⟩⟩

end ATSP.Local
