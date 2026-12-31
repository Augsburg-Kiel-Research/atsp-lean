/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.PathAssignment
public import ATSP.Runtime.PathNormalize
import all ATSP.Path.Packing

/-! # Constructing the two price-disjoint interval paths of Lemma 13 -/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.PathPack
open Finset ATSP.Path Prices Prices.Compact

variable {V : Type} [DecidableEq V] [Fintype V] {s t : V} {p : Point V}
    {x : Amount V} {c : DirectedMetric V} {π : V → ℚ}

def zone (f : V → Bool → Block V) (l : List (Block V)) :=
  univ.filter (fun i => ∃ j b, f j b ∈ l ∧ i ∈ (f j b).1)

def regions (o : BoxLP.Order V) (x : Amount V) (s t : V) (p : Point V) :=
  let P := pack o x s t p
  fun i => zone (tag s t p) (P i)

theorem regions_spec (o : BoxLP.Order V) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (ha : ∀ S, 0 < prices p {s,t} S → Avoids x S.val s t) :
    let D := regions o x s t p
    (∀ i, InSet x (D i) s t) ∧ (∀ i, Saturated (prices p {s,t}) (D i)) ∧
      ∀ S, 0 < prices p {s,t} S → Disjoint (D 0) S.val ∨ Disjoint (D 1) S.val := by
  let f := tag s t p
  let P := pack o x s t p
  have he (l) : zone f l = region f l := by
    ext i
    rw [region_iff]
    exact mem_filter.trans (and_iff_right (mem_univ i))
  have h := blocks H
  obtain ⟨hP,pair⟩ := pack_spec o hx H ha
  change (∀ i, InSet x (zone f (P i)) s t) ∧ (∀ i, Saturated _ (zone f (P i))) ∧
    ∀ S, 0 < prices p {s,t} S → Disjoint (zone f (P 0)) S.val ∨ Disjoint (zone f (P 1)) S.val
  simp only [he]
  refine ⟨fun i => h.lift (hP i),fun _ => h.saturated _,?_⟩
  intro S hs
  by_contra! bad
  obtain ⟨u,hu,h₁⟩ := not_disjoint_iff.mp bad.1
  obtain ⟨v,hv,h₂⟩ := not_disjoint_iff.mp bad.2
  obtain ⟨i,b,hi,hi'⟩ := region_iff.mp hu
  obtain ⟨j,c,hj,hj'⟩ := region_iff.mp hv
  have he : f i b = f j c := h.agree hs ⟨u,hi',h₁⟩ ⟨v,hj',h₂⟩
  rw [← he] at hj
  have hst := pair (show (0 : Fin 2) ≠ 1 by decide) (f i b) hi hj
  have out := disjoint_left.mp S.property.2 h₁
  rcases hst with e|e
  · rw [e] at hi'
    exact out (by simp [mem_singleton.mp (show u ∈ ({s} : Finset V) from hi')])
  · rw [e] at hi'
    exact out (by simp [mem_singleton.mp (show u ∈ ({t} : Finset V) from hi')])

def paths (o : BoxLP.Order V) (x : Amount V) (s t : V) (p : Point V) :=
  intervals o.items x s t p (regions o x s t p)

theorem paths_spec (o : BoxLP.Order V) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (ha : ∀ S, 0 < prices p {s,t} S → Avoids x S.val s t) :
    Pair x (prices p {s,t}) (paths o x s t p) := by
  obtain ⟨hr,hs,hd⟩ := regions_spec o hx H ha
  exact intervals_spec o.full hx H hr hs hd

end ATSP.Runtime.PathPack
