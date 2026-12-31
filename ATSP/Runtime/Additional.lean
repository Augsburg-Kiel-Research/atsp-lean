/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.AdditionalGraph
public import ATSP.Runtime.Repair
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Computing the distance witnesses for additional trials

Run a shortest path computation with the image entry prices. Normalize the
remote shores, preserving the entry bounds on central shores and maximal
images. This gives a legal minimizer for any nonnegative image weights,
including those grouped by the partner walk.
-/

@[expose] public section
namespace ATSP.Runtime.Additional
open Finset ATSP.Path Network Local

variable {V : Type} [DecidableEq V] [Fintype V] {T : Finset V} {s v : V}
    {x : Amount V} {A : Finset (Finset V)} {W : Image A v → ℚ}
    {L : List V} {As : List (Finset V)}

def route (L : List V) (As : List (Finset V)) (x : Amount V) (T : Finset V) (v : V)
    (W : Image A v → ℚ) (s : V) :=
  Paths.normalize L x T (Paths.remotes As v) s (raw L x T v W s)

theorem route_spec (full : ∀ i, i ∈ L) (enum : As.toFinset = A) (hs : Shores x T A)
    (strong : Prices.Strong x T) (hv : v ∈ T) (hw : ∀ M, 0 ≤ W M) (hi : s ∈ T) :
    let m := route L As x T v W s
    Legal x T v A s m ∧ ∀ l, Admissible x T v A s l → cost W s m ≤ cost W s l := by
  obtain ⟨p,hp⟩ := route_of_reach hi (strong _ hi _ hv)
  obtain ⟨q,hq,nd,hq',_⟩ := Local.repair hs hp
  have legal : Legal x T v A s q := ⟨hq,nd,hq'⟩
  have hr := (raw_bound full W legal).1
  have eq : (Paths.remotes As v).toFinset = remote A v := by
    rw [← enum]
    ext R
    simp [Paths.remotes,remote]
  have fix := Paths.repair_spec (A := Paths.remotes As v) full (eq.symm ▸ hs.remote v) hr.route
  rw [eq] at fix
  obtain ⟨hm,nd',once,le⟩ := fix
  have ok : Legal x T v A s (route L As x T v W s) := by
    refine ⟨hm,nd',fun R hR => ?_⟩
    by_cases h : v ∈ R
    · exact (le R (hs.central hR h)).trans (hr.central R hR h)
    exact once _ (mem_filter.mpr ⟨hR,h⟩)
  refine ⟨ok,fun l hl => ?_⟩
  obtain ⟨u,hu,hcost⟩ := improve hs hw hl
  refine le_trans ?_ hcost
  rw [cost_eq W ok,cost_eq W hu]
  refine add_le_add le_rfl (le_trans ?_ (raw_bound full W hu).2)
  rw [edge_sum,edge_sum]
  exact sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (le _ M.outer) (hw M)

def distances (full : ∀ i, i ∈ L) (enum : As.toFinset = A) (hs : Shores x T A)
    (strong : Prices.Strong x T) (hv : v ∈ T) (hw : ∀ M, 0 ≤ W M) : Dist x T v A W where
  d s := cost W s (route L As x T v W s)
  witness _ hi := ⟨_,(route_spec full enum hs strong hv hw hi).1,rfl⟩
  lower _ l h := (route_spec full enum hs strong hv hw h.route.start).2 l h

theorem witness (full : ∀ i, i ∈ L) (enum : As.toFinset = A) (hs : Shores x T A)
    (strong : Prices.Strong x T) (hv : v ∈ T) (hw : ∀ M, 0 ≤ W M) (hi : s ∈ T) :
    Legal x T v A s (route L As x T v W s) ∧
      cost W s (route L As x T v W s) = (distances full enum hs strong hv hw).d s :=
  ⟨(route_spec full enum hs strong hv hw hi).1,rfl⟩

theorem length (full : ∀ i, i ∈ L) (enum : As.toFinset = A) (hs : Shores x T A)
    (strong : Prices.Strong x T) (hv : v ∈ T) (hw : ∀ M, 0 ≤ W M) (hi : s ∈ T) :
    (route L As x T v W s).length < Fintype.card V :=
  (witness full enum hs strong hv hw hi).1.simple.length_le_card

end ATSP.Runtime.Additional
