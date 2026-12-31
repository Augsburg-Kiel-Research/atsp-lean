/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Paths
public import ATSP.Path.Tolls
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Exact shortest support walks with rational tolls

A walk with repeated vertices can be pruned without increasing the
number of entries into any priced set. This bounds the number of
relaxations by the number of vertices, even with zero-cost arcs.
-/

@[expose] public section
namespace ATSP.Runtime.Paths
open Finset Path Network

variable {V : Type*} [DecidableEq V] [Fintype V] {x : Amount V}
    {B D : Finset V} {s t : V} {Y : Prices.Shore B → ℚ} {L l : List V}

def row (s : V) (T : Table V) := T.filterMap fun p => if p.1 = s then some p.2 else none

omit [Fintype V] in
theorem row_mem {T : Table V} : l ∈ row s T ↔ (s,l) ∈ T := by
  rw [row,List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,m⟩,h,e⟩
    change (if u = s then some m else none) = some l at e
    split at e
    · next hu => rwa [hu,Option.some.inj e] at h
    · cases e
  · exact fun h => ⟨(s,l),h,by simp⟩

def shortest (L : List V) (x : Amount V) (D : Finset V) (c : V → V → ℚ) (s t : V) :=
  choose (charge c s) (row s (table x D t c L (Fintype.card V)))

theorem shortest_route {c : V → V → ℚ} (h : shortest L x D c s t = some l) :
    Route x D s t l ∧ l.length < Fintype.card V :=
  sound (row_mem.mp (valid _ h))

theorem shortest_bound (full : ∀ i, i ∈ L) (hn : ∀ S, 0 ≤ Y S) (h : Route x D s t l) :
    ∃ m, shortest L x D (toll Y) s t = some m ∧ charge (toll Y) s m ≤ charge (toll Y) s l := by
  obtain ⟨p,hp,nd,le⟩ := h.prune
  obtain ⟨u,hu,hu'⟩ := optimal (c := toll Y) full hp nd.length_le_card
  obtain ⟨m,hm,hm'⟩ := best (charge (toll Y) s) (row_mem.mpr hu)
  refine ⟨m,hm,hm'.trans (hu'.trans ?_)⟩
  have hh := sum_le_sum (s := univ) (fun S _ => mul_le_mul_of_nonneg_left (le S.val) (hn S))
  rw [← toll_entries Y hp.walk,← toll_entries Y h.walk] at hh
  linarith only [hh]

theorem shortest_spec (full : ∀ i, i ∈ L) (hn : ∀ S, 0 ≤ Y S)
    (hd : Prices.Strong x D) (hs : s ∈ D) (ht : t ∈ D) :
    ∃ m, shortest L x D (toll Y) s t = some m ∧ Route x D s t m ∧
      m.length < Fintype.card V ∧
      ∀ p, Route x D s t p → charge (toll Y) s m ≤ charge (toll Y) s p := by
  obtain ⟨l,hl⟩ := route_of_reach hs (hd _ hs _ ht)
  obtain ⟨m,hm,_⟩ := shortest_bound full hn hl
  obtain ⟨hr,len⟩ := shortest_route hm
  refine ⟨m,hm,hr,len,fun p hp => ?_⟩
  obtain ⟨q,hq,le⟩ := shortest_bound full hn hp
  rwa [Option.some.inj (hq.symm.trans hm)] at le

end ATSP.Runtime.Paths
