/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Shortest
public import ATSP.Deletion.Walks
import Mathlib.Algebra.Order.Group.Defs

/-! # The diameter pair used at an ordinary node -/

@[expose] public section
namespace ATSP.Runtime.Paths
open Finset Path Network Deletion
variable {V : Type*} [DecidableEq V] [Fintype V] {x : Amount V}
    {B D S : Finset V} {s t : V} {Y : Prices.Shore B → ℚ} {L : List V}

def dist (L : List V) (x : Amount V) (D : Finset V) (c : V → V → ℚ) (e : V × V) :=
  charge c e.1 ((shortest L x D c e.1 e.2).getD [])

theorem dist_spec (full : ∀ i, i ∈ L) (hn : ∀ S, 0 ≤ Y S)
    (hd : Prices.Strong x D) (hs : s ∈ D) (ht : t ∈ D) :
    let a := dist L x D (toll Y) (s,t)
    (∃ m, Route x D s t m ∧ charge (toll Y) s m = a) ∧
      ∀ p, Route x D s t p → a ≤ charge (toll Y) s p := by
  obtain ⟨m,he,hr,_,h⟩ := shortest_spec full hn hd hs ht
  simp only [dist,he,Option.getD_some]
  exact ⟨⟨m,hr,rfl⟩,h⟩

def pairs (L : List V) (D : Finset V) :=
  (L.product L).filter fun p => decide (p.1 ∈ D ∧ p.2 ∈ D)

omit [Fintype V] in
theorem pairs_mem (full : ∀ i, i ∈ L) :
    (s,t) ∈ pairs L D ↔ s ∈ D ∧ t ∈ D := by
  simp [pairs,full]

omit [Fintype V] in
theorem pair_count (L : List V) (D : Finset V) :
    (pairs L D).length ≤ L.length * L.length := by
  exact (List.length_filter_le _ _).trans_eq (List.length_product L L)

def farthest (L : List V) (x : Amount V) (D : Finset V) (c : V → V → ℚ) :=
  choose (fun p => -dist L x D c p) (pairs L D)

theorem diameter_spec (full : ∀ i, i ∈ L) (hn : ∀ S, 0 ≤ Y S) (hd : Block x Y S D) :
    ∃ i j, farthest L x D (toll Y) = some (i,j) ∧ i ∈ D ∧ j ∈ D ∧
      Diameter x Y D i j (dist L x D (toll Y) (i,j)) := by
  obtain ⟨s,hs⟩ := hd.inhabited
  obtain ⟨⟨i,j⟩,he,_⟩ := best (fun p => -dist L x D (toll Y) p)
    ((pairs_mem full).mpr ⟨hs,hs⟩)
  obtain ⟨hi,hj⟩ := (pairs_mem full).mp (valid _ he)
  refine ⟨i,j,he,hi,hj,⟨?_,(dist_spec full hn hd.strong hi hj).2⟩⟩
  intro u hu v hv
  obtain ⟨m,hm,hc⟩ := (dist_spec full hn hd.strong hu hv).1
  obtain ⟨p,hp,le⟩ := best (fun p => -dist L x D (toll Y) p)
    ((pairs_mem full).mpr ⟨hu,hv⟩)
  rw [Option.some.inj (hp.symm.trans he)] at le
  exact ⟨m,hm,hc.trans_le (neg_le_neg_iff.mp le)⟩

end ATSP.Runtime.Paths
