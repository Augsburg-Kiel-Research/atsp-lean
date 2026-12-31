/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Sections
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The two sections and the connecting table path

The order of the sections is fixed. Each component has a genuine internal
walk with the indicated endpoints. Revisiting a priced set on its connector
does not increase the coverage credited to the joined walk.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {v : V} {d : Metrics x} {L : Fin 2 → List V}

def Table.link (T : Table x Y) (a b : Middle x v) := T.route v (a.stop,b.start)

theorem Table.link_route (T : Table x Y) (a b : Middle x v) :
    Route x (component x v) a.stop.val b.start.val (T.link a b).path := by
  have h := (T.route v (a.stop,b.start)).route
  rw [T.start,T.stop] at h
  exact h

def Table.join (T : Table x Y) (a b : Middle x v) : Middle x v :=
  ⟨a.start,b.stop,a.path ++ (T.link a b).path ++ b.path,
    (a.route.append (T.link_route a b)).append b.route⟩

theorem Table.join_price (T : Table x Y) (a b : Middle x v) :
    (T.join a b).tolls Y = a.tolls Y + (T.link a b).tolls Y + b.tolls Y := by
  simp only [Middle.tolls,join]
  rw [(a.route.append (T.link_route a b)).walk.charge_append,a.route.walk.charge_append]
  rw [link,T.start]

def Middle.visits (a : Middle x v) := (a.start.val :: a.path).toFinset

theorem Table.join_visits (T : Table x Y) (a b : Middle x v) :
    a.visits ⊆ (T.join a b).visits ∧ b.visits ⊆ (T.join a b).visits := by
  have hb : b.start.val ∈ a.start.val :: (a.path ++ (T.link a b).path) :=
    List.mem_of_getLast? (a.route.append (T.link_route a b)).last
  simp only [Middle.visits,join,subset_iff,List.mem_toFinset,← List.cons_append,
    List.mem_append,List.mem_cons] at hb ⊢
  constructor
  · intro i hi
    exact Or.inl (Or.inl hi)
  · intro i hi
    rcases hi with e|hi
    · exact Or.inl (e.symm ▸ hb)
    · exact Or.inr hi

omit [Fintype V] in
theorem hit_mono {A : Finset V} {i j : V} {l m : List V}
    (h : (i :: l).toFinset ⊆ (j :: m).toFinset) : hit A i l ≤ hit A j m := by
  by_cases hn : Disjoint (j :: m).toFinset A
  · rw [hit,ite_eq_left (disjoint_of_subset_left h hn)]
    exact hit_nonneg _ _ _
  rw [show hit A j m = 1 from ite_eq_right hn]
  exact hit_le _ _ _

theorem Table.join_cover (T : Table x Y) (h : Pair x Y L) (hn : ∀ A, 0 ≤ Y A)
    {a b : Middle x v} (ha : SectionOf a s (L 0)) (hb : SectionOf b s (L 1)) :
    a.covers Y + b.covers Y ≤ (T.join a b).covers Y := by
  have sub {i : V} {l : List V} {m : Middle x v} (hm : SectionOf m i l) :
      m.visits ⊆ (i :: l).toFinset :=
    fun u hu => List.mem_toFinset.mpr ((hm.mem u).mp (List.mem_toFinset.mp hu)).1
  unfold Middle.covers coverage
  rw [← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  rcases (hn A).eq_or_lt with hz|hp
  · simp [← hz]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rcases h.disjoint A hp with hd|hd
  · rw [show hit A.val a.start.val a.path = 0 from
      ite_eq_left (disjoint_of_subset_left (sub ha) hd),zero_add]
    exact hit_mono (T.join_visits a b).2
  · rw [show hit A.val b.start.val b.path = 0 from
      ite_eq_left (disjoint_of_subset_left (sub hb) hd),add_zero]
    exact hit_mono (T.join_visits a b).1

/-- The extra candidate of Appendix H.2, with both aggregate inequalities. -/
theorem Table.connectors (T : Table x Y) (hr : Representatives x R) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) (hd : Internal Y d) (h : Pair x Y L) :
    ∃ m : ∀ v, Middle x v,
      metPrice Y L ≤ (∑ v ∈ R, (m v).covers Y) ∧
      (∑ v ∈ R, (m v).tolls Y) ≤ metPrice Y L + ∑ v ∈ R, T.diameter v := by
  choose a ha using fun v => section_of_walk (h.walk 0) (meets_component hx v (h.walk 0))
  choose b hb using fun v => section_of_walk (h.walk 1) (meets_component hx v (h.walk 1))
  refine ⟨fun v => T.join (a v) (b v),?_,?_⟩
  · rw [metPrice,← sections_sum hr H ha,← sections_sum hr H hb,← sum_add_distrib]
    exact sum_le_sum fun v _ => T.join_cover h H.nonneg (ha v) (hb v)
  · rw [metPrice,← sections_sum hr H ha,← sections_sum hr H hb,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have le : (T.link (a v) (b v)).tolls Y ≤ T.diameter v :=
      (T.cost_bounds hd H.nonneg v _).2.trans (T.bound v _)
    rw [T.join_price]
    linarith [(ha v).toll_le H.nonneg (h.once 0),(hb v).toll_le H.nonneg (h.once 1)]

end ATSP.Path
