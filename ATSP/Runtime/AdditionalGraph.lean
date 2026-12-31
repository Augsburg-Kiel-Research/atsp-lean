/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Shortest
public import ATSP.Local.Images
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # An additive objective for the additional pivot trials

Remove exits from each central shore. Ending at the pivot then makes
the route condition in this graph equivalent to admissibility. A legal
path has one charge per visited maximal image, collected on entry or
at the starting vertex.
-/

@[expose] public section
namespace ATSP.Runtime.Additional
open Finset ATSP.Path Network Local

variable {V : Type} [DecidableEq V] {T R : Finset V} {s i j v : V}
    {x : Amount V} {A : Finset (Finset V)} {l : List V} {W : Image A v → ℚ}

def graph (x : Amount V) (A : Finset (Finset V)) (v : V) : Amount V :=
  fun e => if ∀ R ∈ A, v ∈ R → e.1 ∈ R → e.2 ∈ R then x e else 0

theorem graph_pos : 0 < graph x A v (i,j) ↔
    0 < x (i,j) ∧ ∀ R ∈ A, v ∈ R → i ∈ R → j ∈ R := by
  by_cases h : ∀ R ∈ A, v ∈ R → i ∈ R → j ∈ R
  · rw [graph,ite_eq_left h]
    exact ⟨fun h' => ⟨h',h⟩,And.left⟩
  · simp [graph,h]

theorem once_tail (h : Once R s (i :: l)) : Once R i l := by
  rw [Once,entries_cons] at h
  unfold Once
  by_cases hs : s ∈ R <;> by_cases hi : i ∈ R <;>
    simp [Prices.enters,hs,hi] at h ⊢ <;> linarith

theorem closed (h : Once R s (i :: l)) (q : Route x T i v l) (hv : v ∈ R) (hs : s ∈ R) :
    i ∈ R := by
  by_contra hn
  have hh : hit R i l = 1 :=
    ite_eq_right (not_disjoint_iff.mpr ⟨v,List.mem_toFinset.mpr (List.mem_of_getLast? q.last),hv⟩)
  rw [hit_eq (once_tail h),ite_eq_right hn,zero_add] at hh
  rw [Once,entries_cons,ite_eq_left hs,hh] at h
  simp [Prices.enters,hs] at h
  exact zero_lt_one.not_ge h

theorem restricted (h : Admissible x T v A s l) : Route (graph x A v) T s v l := by
  induction l generalizing s with
  | nil => exact ⟨⟨List.isChain_singleton _,h.route.walk.2⟩,h.route.stays⟩
  | cons i l ih =>
    have tail := ih (s := i)
      ⟨h.route.tail,fun R hr hv => once_tail (h.central R hr hv)⟩
    exact tail.cons h.route.start (graph_pos.mpr ⟨h.route.walk.1.rel,fun R hr hv =>
      closed (h.central R hr hv) h.route.tail hv⟩)

theorem admissible (h : Route (graph x A v) T s v l) : Admissible x T v A s l := by
  refine ⟨⟨⟨?_,h.walk.2⟩,h.stays⟩,fun R hr hv => ?_⟩
  · exact h.walk.1.imp (fun _ _ hp => (graph_pos.mp hp).1)
  · exact once_of_closed h (fun _ _ hi he => (graph_pos.mp he).2 R hr hv hi)

def startCost (W : Image A v → ℚ) (s : V) : ℚ :=
  ∑ M, W M * (if s ∈ M.val then 1 else 0)

def edge (W : Image A v → ℚ) (i j : V) : ℚ :=
  ∑ M, W M * Prices.enters M.val (i,j)

theorem edge_sum (W : Image A v → ℚ) (s : V) (l : List V) :
    charge (edge W) s l = ∑ M, W M * entries M.val s l := by
  induction l generalizing s with
  | nil => simp [entries,charge]
  | cons i l ih =>
    rw [charge,ih]
    simp only [entries_cons,edge,mul_add,sum_add_distrib]

theorem cost_eq (W : Image A v → ℚ) (h : Legal x T v A s l) :
    cost W s l = startCost W s + charge (edge W) s l := by
  rw [edge_sum,startCost,← sum_add_distrib]
  exact sum_congr rfl fun M _ => by rw [hit_eq (h.once _ M.priced),mul_add]

variable [Fintype V] {L : List V}

def raw (L : List V) (x : Amount V) (T : Finset V) (v : V) (W : Image A v → ℚ) (s : V) :=
  (Paths.shortest L (graph x A v) T (edge W) s v).getD []

theorem raw_bound (full : ∀ i, i ∈ L) (W : Image A v → ℚ) (h : Legal x T v A s l) :
    Admissible x T v A s (raw L x T v W s) ∧
    charge (edge W) s (raw L x T v W s) ≤ charge (edge W) s l := by
  obtain ⟨m,hm,le⟩ := Paths.optimal (c := edge W) full (restricted h.admissible)
    h.simple.length_le_card
  obtain ⟨p,hp,le'⟩ := Paths.best (charge (edge W) s) (Paths.row_mem.mpr hm)
  have he : Paths.shortest L (graph x A v) T (edge W) s v = some p := hp
  rw [raw,he,Option.getD_some]
  exact ⟨admissible (Paths.shortest_route he).1,le'.trans le⟩

end ATSP.Runtime.Additional
