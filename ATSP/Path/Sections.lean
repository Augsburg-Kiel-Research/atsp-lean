/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Table
public import ATSP.Path.TwoPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Restricting support paths to the component chain

A support walk meets every component between its endpoints. Its restriction
is contiguous and cannot create extra visits to a shore.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {v i j : V} {l : List V}

omit [Fintype V] [DecidableEq V] in
theorem SupportWalk.reaches_mem (h : SupportWalk x i j l) {u : V} (hu : u ∈ i :: l) :
    Reaches x i u := by
  induction l generalizing i with
  | nil => simp only [List.mem_singleton] at hu; subst i; exact .refl
  | cons k l ih =>
    rcases List.mem_cons.mp hu with e|h'
    · subst u; exact .refl
    exact .head h.1.rel (ih ⟨h.1.tail,h.2⟩ h')

theorem meets_component (hx : PathFeasible s t x) (v : V) (h : SupportWalk x s t l) :
    ∃ i ∈ s :: l, i ∈ component x v := by
  by_cases hs : s ∈ component x v
  · exact ⟨s,List.mem_cons_self,hs⟩
  have ho : s ∈ older x v :=
    mem_older.mpr ⟨from_source hx v,fun h => hs (mem_component.mpr ⟨from_source hx v,h⟩)⟩
  have ht : t ∉ older x v := fun h => (mem_older.mp h).2 (to_sink hx v)
  suffices hh : ∀ i m, SupportWalk x i t m → i ∈ older x v → ∃ j ∈ i :: m, j ∈ component x v by
    exact hh s l h ho
  intro i m
  induction m generalizing i with
  | nil =>
    intro h hi
    have e : i = t := h.2
    exact (ht (e ▸ hi)).elim
  | cons j m ih =>
    intro h hi
    by_cases hj : j ∈ older x v
    · obtain ⟨k,hk,hk'⟩ := ih j ⟨h.1.tail,h.2⟩ hj
      exact ⟨k,List.mem_cons_of_mem _ hk,hk'⟩
    exact ⟨j,by simp,no_skip hx h.1.rel hi hj⟩

structure SectionOf (m : Middle x v) (i : V) (l : List V) : Prop where
  start : i ∈ component x v → m.start.val = i
  mem : ∀ u, u ∈ m.start.val :: m.path ↔ u ∈ i :: l ∧ u ∈ component x v
  entries : ∀ S, ATSP.Path.entries S m.start.val m.path ≤ ATSP.Path.entries S i l
  once : ∀ S, Once S i l → Once S m.start.val m.path

private theorem one_section (hi : i ∈ component x v)
    (hn : ∀ j ∈ l, j ∉ component x v) :
    ∃ m : Middle x v, SectionOf m i l := by
  let a : component x v := ⟨i,hi⟩
  let m : Middle x v := ⟨a,a,[],⟨⟨List.isChain_singleton _,rfl⟩,by simp [a,hi]⟩⟩
  refine ⟨m,fun _ => rfl,fun u => ?_,fun S => entries_nonneg _ _ _,fun S _ => ?_⟩
  · change u ∈ [i] ↔ _
    rw [List.mem_singleton,List.mem_cons]
    exact ⟨fun e => ⟨Or.inl e,e.symm ▸ hi⟩,fun h =>
      h.1.resolve_right (fun k => hn _ k h.2)⟩
  · unfold Once; change (0 : ℚ) ≤ _; split <;> simp

omit [Fintype V] in
private theorem once_tail {S : Finset V} (h : Once S i (j :: l)) : Once S j l := by
  rw [Once,entries_cons] at h
  unfold Once
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [enters,hi,hj] at h ⊢ <;> linarith

theorem section_of_walk (h : SupportWalk x i t l)
    (hmeet : ∃ j ∈ i :: l, j ∈ component x v) :
    ∃ m : Middle x v, SectionOf m i l := by
  induction l generalizing i with
  | nil =>
    simp only [List.mem_singleton,exists_eq_left] at hmeet
    exact one_section hmeet (by simp)
  | cons j l ih =>
    by_cases ht : ∃ u ∈ j :: l, u ∈ component x v
    swap
    · have hi : i ∈ component x v := by
        obtain ⟨u,hu,hu'⟩ := hmeet
        rcases List.mem_cons.mp hu with e|h'
        · exact e ▸ hu'
        exact (ht ⟨u,h',hu'⟩).elim
      exact one_section hi fun u hu hu' => ht ⟨u,hu,hu'⟩
    have htail : SupportWalk x j t l := ⟨h.1.tail,h.2⟩
    obtain ⟨m,hm⟩ := ih htail ht
    by_cases hi : i ∈ component x v
    swap
    · refine ⟨m,fun e => (hi e).elim,fun u => ?_,fun S => ?_,fun S hs => hm.once S (once_tail hs)⟩
      · rw [hm.mem,List.mem_cons (a := u) (b := i)]
        exact ⟨fun hh => ⟨Or.inr hh.1,hh.2⟩,fun hh =>
          ⟨hh.1.resolve_left (fun e => hi (e ▸ hh.2)),hh.2⟩⟩
      · rw [entries_cons]
        exact (hm.entries S).trans (le_add_of_nonneg_left (by unfold enters; split <;> simp))
    have hj : j ∈ component x v := by
      obtain ⟨u,hu,hu'⟩ := ht
      exact mem_component.mpr
        ⟨(htail.reaches_mem hu).trans (mem_component.mp hu').1,
          (mem_component.mp hi).2.tail h.1.rel⟩
    have he := hm.start hj
    subst j
    let m' : Middle x v := ⟨⟨i,hi⟩,m.stop,m.start.val :: m.path,m.route.cons hi h.1.rel⟩
    have he' (S : Finset V) :
        entries S m'.start.val m'.path ≤ entries S i (m.start.val :: l) :=
      add_le_add_right (hm.entries S) _
    refine ⟨m',fun _ => rfl,fun u => ?_,he',fun S hs => (he' S).trans hs⟩
    change u ∈ i :: m.start.val :: m.path ↔ _
    rw [List.mem_cons,hm.mem,List.mem_cons (a := u) (b := i)]
    by_cases e : u = i <;> simp [e,hi]

theorem SectionOf.hit_eq {m : Middle x v} (h : SectionOf m i l)
    (H : System (terminals s t) (arcCost c) x Y π)
    {A} (hp : 0 < Y A) :
    hit A.val m.start.val m.path =
      if A.val ⊆ component x v then hit A.val i l else 0 := by
  by_cases hs : A.val ⊆ component x v
  · have he : Disjoint (m.start.val :: m.path).toFinset A.val ↔ Disjoint (i :: l).toFinset A.val := by
      rw [disjoint_left,disjoint_left]
      simp only [List.mem_toFinset,h.mem]
      exact ⟨fun hh u hu hu' => hh ⟨hu,hs hu'⟩ hu',fun hh u hu => hh hu.1⟩
    simp only [ite_eq_left hs,hit,he]
  · have hd : Disjoint (component x v) A.val :=
      disjoint_left.mpr fun u hu hu' => hs (shore_inside H hp hu' hu)
    rw [ite_eq_right hs,hit_of_disjoint m.route hd]

theorem sections_sum (hr : Representatives x R) (H : System (terminals s t) (arcCost c) x Y π)
    {m : ∀ v, Middle x v} (hm : ∀ v, SectionOf (m v) i l) :
    ∑ v ∈ R, (m v).covers Y = coverage Y i l := by
  unfold Middle.covers coverage
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rcases (H.nonneg A).eq_or_lt with hz | hp
  · simp [← hz]
  obtain ⟨u,hu⟩ := A.property.1
  obtain ⟨v,hv,he⟩ := hr.all u
  rw [sum_eq_single_of_mem v hv,(hm v).hit_eq H hp,ite_eq_left (shore_inside H hp hu he)]
  intro j hj hn
  have hh : ¬ A.val ⊆ component x j :=
    fun h => hn (hr.unique hj hv ((component_eq (h hu)).symm.trans (component_eq he)))
  rw [(hm j).hit_eq H hp,ite_eq_right hh,mul_zero]

theorem SectionOf.toll_le {m : Middle x v} (h : SectionOf m i l)
    (hn : ∀ A, 0 ≤ Y A) (ho : ∀ A, 0 < Y A → Once A.val i l) :
    m.tolls Y ≤ m.covers Y := by
  have he := coverage_eq Y m.route.walk (fun A hp => h.once A (ho A hp)) hn
  rw [Middle.tolls,Middle.covers,he]
  linarith [half_nonneg hn m.start.val,half_nonneg hn m.stop.val]

end ATSP.Path
