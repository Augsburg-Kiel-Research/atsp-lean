/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ActivePorts
public import ATSP.Path.ComponentPrice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-! # The successor permutation of the support components

The closing incidence goes from the sink component to the source component.
It is kept distinct even when there is only one component.
-/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {u v w i j : V}

def Step (x : Amount V) (s t v w : V) : Prop :=
  (t ∈ component x v ∧ s ∈ component x w) ∨
    ∃ i j, i ∈ component x v ∧ j ∈ component x w ∧ j ∉ component x v ∧ 0 < x (i,j)

theorem boundary_source (hx : PathFeasible s t x) (hi : i ∈ component x v)
    (hj : j ∉ component x v) (he : 0 < x (i,j)) : t ∉ component x v := by
  intro ht
  exact hj (mem_component.mpr ⟨(to_sink hx j).trans (mem_component.mp ht).1,
    (mem_component.mp hi).2.tail he⟩)

theorem boundary_target (hx : PathFeasible s t x) (hi : i ∈ component x v)
    (hj : j ∉ component x v) (he : 0 < x (i,j)) (hw : j ∈ component x w) :
    s ∉ component x w := by
  intro hs
  have hre : Reaches x j i :=
    (mem_component.mp hw).1.trans ((mem_component.mp hs).2.trans (from_source hx i))
  exact hj (mem_component.mpr ⟨hre.trans (mem_component.mp hi).1,(mem_component.mp hi).2.tail he⟩)

private theorem boundary_next (hx : PathFeasible s t x) (hi : i ∈ component x v)
    (hj : j ∉ component x v) (he : 0 < x (i,j)) {k l : V} (hk : k ∈ component x v)
    (he' : 0 < x (k,l)) (hr : Reaches x j l) : component x j = component x l := by
  have ho : k ∈ older x j := mem_older.mpr
    ⟨((mem_component.mp hk).1.trans (mem_component.mp hi).2).tail he,
      fun h => hj (mem_component.mpr
        ⟨h.trans (mem_component.mp hk).1,(mem_component.mp hi).2.tail he⟩)⟩
  have hl := no_skip hx he' ho (fun h => (mem_older.mp h).2 hr)
  exact (component_eq hl).symm

theorem Step.unique (hx : PathFeasible s t x) (h : Step x s t v w) (h' : Step x s t v u) :
    component x w = component x u := by
  rcases h with ⟨ht,hs⟩|⟨a,b,ha,hb,hb',he⟩ <;>
    rcases h' with ⟨ht',hs'⟩|⟨i,j,hi,hj,hj',he'⟩
  · exact (component_eq hs).symm.trans (component_eq hs')
  · exact (boundary_source hx hi hj' he' ht).elim
  · exact (boundary_source hx ha hb' he ht').elim
  · rw [← component_eq hb,← component_eq hj]
    rcases ordered hx b j with hr|hr
    · exact boundary_next hx ha hb' he hi he' hr
    · exact (boundary_next hx hi hj' he' ha he hr).symm

theorem step_next (hr : Representatives x R) (hx : PathFeasible s t x) (v : V) :
    ∃ w ∈ R, Step x s t v w := by
  obtain ⟨a⟩ := (exitPorts hx v).trim.nonempty
  rcases exit_cases hx v a with ⟨ht,_⟩|⟨j,_,hj,he⟩
  · obtain ⟨w,hw,hs⟩ := hr.all s
    exact ⟨w,hw,Or.inl ⟨ht ▸ a.val.1.property,hs⟩⟩
  · obtain ⟨w,hw,hs⟩ := hr.all j
    exact ⟨w,hw,Or.inr ⟨_,_,a.val.1.property,hs,hj,he⟩⟩

theorem step_prev (hr : Representatives x R) (hx : PathFeasible s t x) (w : V) :
    ∃ v ∈ R, Step x s t v w := by
  obtain ⟨a⟩ := (entryPorts hx w).trim.nonempty
  rcases entrance_cases hx w a with ⟨hs,_⟩|⟨j,_,hj,he⟩
  · obtain ⟨v,hv,ht⟩ := hr.all t
    exact ⟨v,hv,Or.inl ⟨ht,hs ▸ a.val.1.property⟩⟩
  · obtain ⟨v,hv,hs⟩ := hr.all j
    have hn : a.val.1.val ∉ component x v := by
      intro h
      rw [← component_eq a.val.1.property,component_eq h] at hj
      exact hj hs
    exact ⟨v,hv,Or.inr ⟨_,_,hs,a.val.1.property,hn,he⟩⟩

theorem next_perm (hr : Representatives x R) (hx : PathFeasible s t x) :
    ∃ f : Equiv.Perm R, ∀ v, Step x s t v.val (f v).val := by
  choose g hg hs using step_next hr hx
  let f : R → R := fun v => ⟨g v.val,hg _⟩
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨v,hv,he⟩ := step_prev hr hx w.val
    exact ⟨⟨v,hv⟩,Subtype.ext (hr.unique (hg v) w.property (Step.unique hx (hs v) he))⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,rfl⟩),fun v => hs v.val⟩

theorem Step.ends (hx : PathFeasible s t x) (h : Step x s t v w) :
    t ∈ component x v ↔ s ∈ component x w := by
  rcases h with ⟨ht,hs⟩|⟨a,b,ha,hb,hb',he⟩
  · exact iff_of_true ht hs
  · exact iff_of_false (boundary_source hx ha hb' he) (boundary_target hx ha hb' he hb)

theorem Step.right (hx : PathFeasible s t x) (h : Step x s t v w)
    (hi : i ∈ component x v) (hj : j ∉ component x v) (he : 0 < x (i,j)) :
    j ∈ component x w ∧ i ∉ component x w := by
  have eq := Step.unique hx (w := j) (.inr ⟨_,_,hi,self_component x j,hj,he⟩) h
  have hw : j ∈ component x w := eq ▸ self_component x j
  refine ⟨hw,fun h' => hj ?_⟩
  rw [← component_eq hi,component_eq h']
  exact hw

theorem Step.left (hx : PathFeasible s t x) (hr : Representatives x R)
    (v w : R) (h : Step x s t v.val w.val) (hi : i ∉ component x w.val)
    (hj : j ∈ component x w.val) (he : 0 < x (i,j)) :
    i ∈ component x v.val ∧ j ∉ component x v.val := by
  obtain ⟨u,hu,hu'⟩ := hr.all i
  have hn : j ∉ component x u := by
    intro h'
    rw [← component_eq hj,component_eq h'] at hi
    exact hi hu'
  obtain ⟨f,hf⟩ := next_perm hr hx
  have h' : Step x s t u w.val := .inr ⟨i,j,hu',hj,hn,he⟩
  have e₁ : f v = w := Subtype.ext (hr.unique (f v).property w.property (Step.unique hx (hf v) h))
  have e₂ : f ⟨u,hu⟩ = w := Subtype.ext
    (hr.unique (f ⟨u,hu⟩).property w.property (Step.unique hx (hf ⟨u,hu⟩) h'))
  have eq : u = v.val := congrArg Subtype.val (f.injective (e₂.trans e₁.symm))
  exact eq ▸ And.intro hu' hn

end ATSP.Path
