/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Sparse
public import ATSP.Runtime.NormalizeBlocks
public import ATSP.Path.TwoPaths

/-! # Normalizing the two paths inside saturated regions

Find a support path by the finite distance table, using tolls computed
from the compact LP point. A sweep over its positive shores and a final
pruning step give simple interval paths inside the prescribed regions.
-/

@[expose] public section
namespace ATSP.Runtime.PathPack
open Finset ATSP.Path Prices Prices.Compact

variable {V : Type*} [DecidableEq V] [Fintype V] {s t u v : V} {p : Point V}
    {x : Amount V} {π : V → ℚ} {c : DirectedMetric V} {L : List V}

def interval (L : List V) (x : Amount V) (s t : V) (p : Point V)
    (D : Finset V) (u v : V) : List V :=
  Paths.normalize L x D (Paths.positiveList L p {s,t}) u
    ((Paths.shortest L x D (Sparse.edge p {s,t}) u v).getD [])

theorem interval_spec {D : Finset V} (full : ∀ i, i ∈ L)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (hu : u ∈ D) (hr : InSet x D u v) (hs : Saturated (prices p {s,t}) D) :
    let l := interval L x s t p D u v
    Route x D u v l ∧ (u :: l).Nodup ∧ l.length < Fintype.card V ∧
      ∀ S, 0 < prices p {s,t} S → Once S.val u l := by
  let A := Paths.positiveList L p {s,t}
  have lam : ∀ U ∈ A, ∀ T ∈ A, Disjoint U T ∨ U ⊆ T ∨ T ⊆ U := by
    intro U hU T hT
    obtain ⟨R,rfl,hR⟩ := (Paths.positiveList_mem full).mp hU
    obtain ⟨S,rfl,hS⟩ := (Paths.positiveList_mem full).mp hT
    exact H.laminar _ _ hR hS
  have strong : ∀ U ∈ A, Strong x U := by
    intro U hU
    obtain ⟨R,rfl,hR⟩ := (Paths.positiveList_mem full).mp hU
    exact H.strong _ hR
  have allowed : ∀ U ∈ A, Disjoint D U ∨ U ⊆ D ∨ D ⊆ U := by
    intro U hU
    obtain ⟨R,rfl,hR⟩ := (Paths.positiveList_mem full).mp hU
    exact or_iff_not_imp_left.mpr fun h => .inl (hs R hR (not_disjoint_iff.mp h))
  obtain ⟨l,hl⟩ := route_of_reach hu hr
  obtain ⟨m,hm,_⟩ := Paths.shortest_bound full H.nonneg hl
  obtain ⟨route,nd,len,ho⟩ := Paths.normalize_spec full lam strong allowed
    (Paths.shortest_route hm).1
  simp only [interval,Sparse.edge_eq,hm,Option.getD_some]
  exact ⟨route,nd,len,fun S hS => ho S.val ((Paths.positiveList_mem full).mpr ⟨S,rfl,hS⟩)⟩

def intervals (L : List V) (x : Amount V) (s t : V) (p : Point V)
    (D : Fin 2 → Finset V) : Fin 2 → List V :=
  fun i => interval L x s t p (D i) s t

variable {D : Fin 2 → Finset V}

theorem intervals_spec (full : ∀ i, i ∈ L) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x (prices p {s,t}) π)
    (hr : ∀ i, InSet x (D i) s t)
    (hs : ∀ i, Saturated (prices p {s,t}) (D i))
    (hd : ∀ S, 0 < prices p {s,t} S → Disjoint (D 0) S.val ∨ Disjoint (D 1) S.val) :
    Pair x (prices p {s,t}) (intervals L x s t p D) := by
  have start (i : Fin 2) : s ∈ D i := by
    rcases Relation.ReflTransGen.cases_head (hr i) with e|⟨_,h,_⟩
    · exact (hx.distinct e).elim
    · exact h.1
  have spec (i : Fin 2) := interval_spec full H (start i) (hr i) (hs i)
  have sub (i : Fin 2) : (s :: intervals L x s t p D i).toFinset ⊆ D i :=
    fun _ hj => (spec i).1.stays _ (List.mem_toFinset.mp hj)
  exact ⟨fun i => (spec i).1.walk,fun i => (spec i).2.1,fun i => (spec i).2.2.2,
    fun S hS => (hd S hS).imp (disjoint_of_subset_left (sub 0)) (disjoint_of_subset_left (sub 1))⟩

end ATSP.Runtime.PathPack
