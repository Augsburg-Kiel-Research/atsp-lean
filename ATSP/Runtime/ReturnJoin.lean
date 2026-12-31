/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnOrder
public import ATSP.Path.ReturnPlan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Extracting and joining the two path sections in each component -/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Prices

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {v i j : V} {l : List V} {R : Finset V} {Y : Shore {s,t} → ℚ}
    {π : V → ℚ} {c : DirectedMetric V} {L : Fin 2 → List V}

def singleSection (hi : i ∈ component x v) (hn : ∀ j ∈ l, j ∉ component x v) :
    {m : Middle x v // SectionOf m i l} := by
  let a : component x v := ⟨i,hi⟩
  let m : Middle x v := ⟨a,a,[],⟨⟨List.isChain_singleton _,rfl⟩,by simp [a,hi]⟩⟩
  refine ⟨m,fun _ => rfl,fun u => ?_,fun S => entries_nonneg _ _ _,fun S _ => ?_⟩
  · change u ∈ [i] ↔ _
    rw [List.mem_singleton,List.mem_cons]
    exact ⟨fun e => ⟨Or.inl e,e.symm ▸ hi⟩,fun h =>
      h.1.resolve_right (fun k => hn _ k h.2)⟩
  · unfold Once; change (0 : ℚ) ≤ _; split <;> simp

omit [Fintype V] in
theorem once_tail {S : Finset V} (h : Once S i (j :: l)) : Once S j l := by
  rw [Once,entries_cons] at h
  unfold Once
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [enters,hi,hj] at h ⊢ <;> linarith

/-- Keep exactly the visits in the component. Leaving and re-entering
would make the skipped vertices members of the same strong component. -/
def restrictPath (x : Amount V) (v t i : V) (l : List V) (h : SupportWalk x i t l)
    (meet : ∃ j ∈ i :: l, j ∈ component x v) :
    {m : Middle x v // SectionOf m i l} := by
  match l with
  | [] =>
    simp only [List.mem_singleton,exists_eq_left] at meet
    exact singleSection meet (by simp)
  | j :: l =>
    if ht : ∃ u ∈ j :: l, u ∈ region x v then
      have hh : ∃ u ∈ j :: l, u ∈ component x v := by rwa [region_eq] at ht
      have tail : SupportWalk x j t l := ⟨h.1.tail,h.2⟩
      let m := restrictPath x v t j l tail hh
      have hm := m.property
      if hi : i ∈ region x v then
        have hi' : i ∈ component x v := by rwa [region_eq] at hi
        have hj : j ∈ component x v := by
          obtain ⟨u,hu,hu'⟩ := hh
          exact mem_component.mpr
            ⟨(tail.reaches_mem hu).trans (mem_component.mp hu').1,
              (mem_component.mp hi').2.tail h.1.rel⟩
        have he := hm.start hj
        have hs : Route x (component x v) j m.val.stop.val m.val.path := by
          have hroute := m.val.route; rw [he] at hroute; exact hroute
        let a : Middle x v := ⟨⟨i,hi'⟩,m.val.stop,j :: m.val.path,hs.cons hi' h.1.rel⟩
        have le (S : Finset V) : entries S a.start.val a.path ≤ entries S i (j :: l) := by
          have hh' := hm.entries S
          rw [he] at hh'
          exact add_le_add_right hh' _
        refine ⟨a,fun _ => rfl,fun u => ?_,le,fun S hS => (le S).trans hS⟩
        have hh' := hm.mem u
        rw [he] at hh'
        change u ∈ i :: j :: m.val.path ↔ _
        rw [List.mem_cons,hh',List.mem_cons (a := u) (b := i)]
        by_cases e : u = i <;> simp [e,hi']
      else
        have hi' : i ∉ component x v := by rwa [region_eq] at hi
        refine ⟨m.val,fun e => (hi' e).elim,fun u => ?_,fun S => ?_,
          fun S hS => hm.once S (once_tail hS)⟩
        · rw [hm.mem,List.mem_cons (a := u) (b := i)]
          exact ⟨fun h => ⟨Or.inr h.1,h.2⟩,fun h =>
            ⟨h.1.resolve_left (fun e => hi' (e ▸ h.2)),h.2⟩⟩
        · rw [entries_cons]
          exact (hm.entries S).trans (le_add_of_nonneg_left (by unfold enters; split <;> simp))
    else
      have hn : ¬∃ u ∈ j :: l, u ∈ component x v := by rwa [region_eq] at ht
      have hi : i ∈ component x v := by
        obtain ⟨u,hu,hu'⟩ := meet
        rcases List.mem_cons.mp hu with e|h'
        · exact e ▸ hu'
        exact (hn ⟨u,h',hu'⟩).elim
      exact singleSection hi (fun u hu hu' => hn ⟨u,hu,hu'⟩)
termination_by structural l

def piece (hx : PathFeasible s t x) (pair : Pair x Y L) (k : Fin 2) (v : V) :=
  restrictPath x v t s (L k) (pair.walk k) (meets_component hx v (pair.walk k))

def join (T : Path.Table x Y) (hx : PathFeasible s t x) (pair : Pair x Y L) (v : V) :=
  T.join (piece hx pair 0 v).val (piece hx pair 1 v).val

theorem join_spec (T : Path.Table x Y) (hr : Representatives x R) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) {d : Metrics x} (hd : Internal Y d)
    (pair : Pair x Y L) :
    let m := join T hx pair
    metPrice Y L ≤ (∑ v ∈ R, (m v).covers Y) ∧
      (∑ v ∈ R, (m v).tolls Y) ≤ metPrice Y L + ∑ v ∈ R, T.diameter v := by
  let a v := (piece hx pair 0 v).val
  let b v := (piece hx pair 1 v).val
  have ha (v) : SectionOf (a v) s (L 0) := (piece hx pair 0 v).property
  have hb (v) : SectionOf (b v) s (L 1) := (piece hx pair 1 v).property
  constructor
  · rw [metPrice,← sections_sum hr H ha,← sections_sum hr H hb,← sum_add_distrib]
    exact sum_le_sum fun v _ => T.join_cover pair H.nonneg (ha v) (hb v)
  · rw [metPrice,← sections_sum hr H ha,← sections_sum hr H hb,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have le : (T.link (a v) (b v)).tolls Y ≤ T.diameter v :=
      (T.cost_bounds hd H.nonneg v _).2.trans (T.bound v _)
    change (T.join (a v) (b v)).tolls Y ≤ _
    rw [T.join_price]
    linarith [(ha v).toll_le H.nonneg (pair.once 0),(hb v).toll_le H.nonneg (pair.once 1)]

end ATSP.Runtime.Return
