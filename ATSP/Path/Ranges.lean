/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Match
public import ATSP.Path.Table
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # The ranges of adjusted potential at active labels (Lemma 20) -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

structure Extremes {F : Type*} (f : F → ℚ) (lo hi : ℚ) : Prop where
  bounds : ∀ i, lo ≤ f i ∧ f i ≤ hi
  min : ∃ i, f i = lo
  max : ∃ i, f i = hi

theorem extremes {F : Type*} [Fintype F] (ne : Nonempty F) (f : F → ℚ) :
    ∃ lo hi, Extremes f lo hi := by
  obtain ⟨i,_,hlo⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨j,_,hhi⟩ := exists_max_image univ f univ_nonempty
  exact ⟨_,_,fun k => ⟨hlo k (mem_univ _),hhi k (mem_univ _)⟩,⟨i,rfl⟩,j,rfl⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {v w : V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def enterAdj (Y : Shore {s,t} → ℚ) (π : V → ℚ) (a : Entrances hx v) :=
  potential Y π a.val.1.val + halfPrice Y a.val.1.val

def exitAdj (Y : Shore {s,t} → ℚ) (π : V → ℚ) (a : Exits hx v) :=
  potential Y π a.val.1.val - halfPrice Y a.val.1.val

theorem Match.adjusted (H : System (terminals s t) (arcCost c) x Y π)
    {a : Exits hx v} {b : Entrances hx w} (h : Match a b) :
    exitAdj Y π a + (if t ∈ component x v then π t - π s else 0) ≤ enterAdj Y π b := by
  unfold exitAdj enterAdj
  rcases h with ⟨_,_,ht,hs⟩|⟨ha,hb⟩
  · have hm : t ∈ component x v := ht ▸ a.val.1.property
    rw [ht,hs,ite_eq_left hm,potential,potential,halfPrice_zero _ (show s ∈ ({s,t} : Finset V)
      by simp)]
    linarith
  · have he : b.val.1.val ∉ component x v ∧ 0 < x (a.val.1.val,b.val.1.val) := by
      rcases exit_cases hx v a with ⟨_,h'⟩|⟨j,hj,hj',he⟩
      · exact (Option.not_mem_none _ (h'.symm.trans ha)).elim
      have eq := Option.some.inj (hj.symm.trans ha)
      exact eq ▸ And.intro hj' he
    have hn : a.val.1.val ∉ component x w := by
      intro h'
      apply he.1
      rw [← component_eq a.val.1.property,component_eq h']
      exact b.val.1.property
    rw [ite_eq_right (boundary_source hx a.val.1.property he.1 he.2)]
    have hc := cross_price H b.val.1.property hn
    rw [entryPrice,← toll_eq] at hc
    linarith [arc_cost H he.2,c.nonneg a.val.1.val b.val.1.val]

theorem Table.adjusted (T : Table x Y) (H : System (terminals s t) (arcCost c) x Y π)
    (a : Exits hx v) (b : Entrances hx v) :
    enterAdj Y π b - exitAdj Y π a ≤ T.diameter v := by
  let p := (b.val.1,a.val.1)
  have he := T.coverage_eq H.nonneg v p
  have hw := (T.route v p).route.walk
  have hc := walk_cost H hw
  have hn := charge_nonneg c.nonneg (T.route v p).start.val (T.route v p).path
  rw [Middle.tolls,T.start] at he
  rw [T.start,T.stop] at hc
  rw [T.start] at hn
  change potential Y π p.1.val + halfPrice Y p.1.val -
    (potential Y π p.2.val - halfPrice Y p.2.val) ≤ _
  linarith [T.bound v p]

theorem boundary_sum (hr : Representatives x R)
    {f : Equiv.Perm R} {A B : V → ℚ} {p : ℚ}
    (h : ∀ v : R, B v.val + (if t ∈ component x v.val then p else 0) ≤ A (f v).val) :
    (∑ v ∈ R, B v) + p ≤ ∑ v ∈ R, A v := by
  obtain ⟨v,hv,ht⟩ := hr.all t
  have eq : ∑ r : R, (if t ∈ component x r.val then p else 0) = p := by
    rw [sum_eq_single_of_mem (⟨v,hv⟩ : R) (mem_univ _),ite_eq_left ht]
    intro r _ hn
    exact ite_eq_right fun h' => hn (Subtype.ext
      (hr.unique r.property hv ((component_eq h').symm.trans (component_eq ht))))
  have he := sum_le_sum (s := univ) (fun v _ => h v)
  rw [sum_add_distrib,eq,Equiv.sum_comp f (fun i => A i.val),sum_coe_sort R A,
    sum_coe_sort R B] at he
  exact he

/-- Both inequalities of Lemma 20. The extrema are taken over strictly
positive incidences, including the two separate terminal labels. -/
theorem range_bounds (hr : Representatives x R) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) (T : Table x Y)
    {a A b B : V → ℚ}
    (hin : ∀ v, Extremes (enterAdj Y π : Entrances hx v → ℚ) (a v) (A v))
    (hout : ∀ v, Extremes (exitAdj Y π : Exits hx v → ℚ) (b v) (B v)) :
    (∑ v ∈ R, (B v - b v)) ≤ (∑ v ∈ R, T.diameter v) - (π t - π s) ∧
    (∑ v ∈ R, (A v - a v)) ≤ (∑ v ∈ R, T.diameter v) - (π t - π s) := by
  obtain ⟨f,hf⟩ := next_perm hr hx
  have gap (v) : A v - b v ≤ T.diameter v := by
    obtain ⟨i,hi⟩ := (hin v).max
    obtain ⟨j,hj⟩ := (hout v).min
    rw [← hi,← hj]
    exact T.adjusted H j i
  have hg := sum_le_sum (s := R) (fun v _ => gap v)
  rw [sum_sub_distrib] at hg
  have high : (∑ v ∈ R, B v) + (π t - π s) ≤ ∑ v ∈ R, A v := by
    refine boundary_sum hr (t := t) (f := f) fun v => ?_
    obtain ⟨i,hi⟩ := (hout v.val).max
    obtain ⟨j,hj⟩ := (hf v).match_forward hx i
    rw [← hi]
    exact (hj.adjusted H).trans ((hin _).bounds j).2
  have low : (∑ v ∈ R, b v) + (π t - π s) ≤ ∑ v ∈ R, a v := by
    refine boundary_sum hr (t := t) (f := f) fun v => ?_
    obtain ⟨j,hj⟩ := (hin (f v).val).min
    obtain ⟨i,hi⟩ := (hf v).match_backward hx hr v (f v) j
    rw [← hj]
    exact (add_le_add_left ((hout _).bounds i).1 _).trans (hi.adjusted H)
  rw [sum_sub_distrib,sum_sub_distrib]
  constructor <;> linarith

end ATSP.Path
