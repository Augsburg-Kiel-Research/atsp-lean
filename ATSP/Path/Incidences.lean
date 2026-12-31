/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Setup
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Boundary incidences at the physical stage

A positive boundary arc has a unique exit label. The subdivision vertex
contributes one additional label. On the arrival side exactly the two
terminal arcs are interchanged. This includes the case of only one SCC.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V}

abbrev Arc (V : Type*) := Option V × Option V
abbrev Crossing (hx : PathFeasible s t x) (R : Finset V) := Σ v : R, Exits hx v.val

def outer (x : Amount V) : Arc V → Prop
  | (some i,some j) => j ∉ component x i
  | (i,j) => i ≠ j

open scoped Classical

def first (s : V) : Arc V := (none,some s)
def last (t : V) : Arc V := (some t,none)

def dep : Option (Crossing hx R) → Arc V
  | none => first s
  | some a => (some a.2.val.1.val,a.2.val.2)

def arr : Option (Crossing hx R) → Arc V
  | none => last t
  | some a => if a.2.val.2 = none then first s else dep (some a)

def q : Option (Crossing hx R) → ℚ
  | none => 1
  | some a => (exitPorts hx a.1.val).trim.mass a.2

theorem dep_mass (a : Option (Crossing hx R)) :
    outer x (dep a) ∧ subdivide s t x (dep a) = q a := by
  rcases a with _|⟨v,⟨⟨i,_|j⟩,hp⟩⟩
  · simp [dep,first,outer,subdivide,q]
  · exact ⟨by simp [dep,outer],rfl⟩
  · change 0 < (if j ∈ component x v.val then 0 else x (i.val,j)) at hp
    split at hp
    · exact (lt_irrefl _ hp).elim
    · next hj =>
      change j ∉ component x i.val ∧ x (i.val,j) = if j ∈ component x v.val then 0 else x (i.val,j)
      rw [component_eq i.property,ite_eq_right hj]
      exact ⟨hj,rfl⟩

theorem arr_eq (C : Chain hx R) (a : Crossing hx R) :
    arr (some a) = ((C.pair a.1 a.2).val.2,some (C.pair a.1 a.2).val.1.val) := by
  rcases C.matched a.1 a.2 with ⟨h,h',_,hs⟩|⟨h,h'⟩
  · simp [arr,h,h',hs,first]
  · simp [arr,h,h',dep]

theorem dep_injective (hx : PathFeasible s t x) (hr : Representatives x R) :
    Function.Injective (dep (hx := hx) (R := R)) := by
  rintro (_|⟨v,a⟩) (_|⟨w,b⟩) h
  · rfl
  · cases h
  · cases h
  have he := Prod.mk.inj h
  have e : a.val.1.val = b.val.1.val := Option.some.inj he.1
  have hw : a.val.1.val ∈ component x w.val := e.symm ▸ b.val.1.property
  have eq := same_component hr a.val.1.property hw
  subst w
  have ab : a = b := Subtype.ext (Prod.ext (Subtype.ext e) he.2)
  rw [ab]

theorem dep_range (hx : PathFeasible s t x) (hr : Representatives x R) (e : Arc V)
    (he : outer x e) (hp : 0 < subdivide s t x e) :
    e ∈ Set.range (dep (hx := hx) (R := R)) := by
  rcases e with ⟨_|i,_|j⟩
  · exact (lt_irrefl _ hp).elim
  · change 0 < (if j = s then (1:ℚ) else 0) at hp
    split at hp
    · next hj => exact ⟨none,by rw [hj]; rfl⟩
    · exact (lt_irrefl _ hp).elim
  · obtain ⟨v,hv,hi⟩ := hr.all i
    exact ⟨some ⟨⟨v,hv⟩,⟨(⟨i,hi⟩,none),hp⟩⟩,rfl⟩
  · obtain ⟨v,hv,hi⟩ := hr.all i
    change j ∉ component x i at he
    rw [component_eq hi] at he
    have hh : 0 < (if j ∈ component x v then 0 else x (i,j)) := by
      rw [ite_eq_right he]; exact hp
    exact ⟨some ⟨⟨v,hv⟩,⟨(⟨i,hi⟩,some j),hh⟩⟩,rfl⟩

theorem last_dep (a : Crossing hx R) (h : a.2.val.2 = none) :
    dep (some a) = last t := by
  rcases exit_cases hx a.1.val a.2 with ⟨ht,_⟩|⟨j,hj,_⟩
  · exact Prod.ext (congrArg some ht) h
  · exact (Option.not_mem_none _ (h.symm.trans hj)).elim

theorem closing_label (hx : PathFeasible s t x) (hr : Representatives x R) :
    ∃ a : Crossing hx R, a.2.val.2 = none := by
  obtain ⟨_|a,he⟩ := dep_range hx hr (last t) (by simp [outer,last]) (by simp [last,subdivide])
  · cases he
  · exact ⟨a,(Prod.mk.inj he).2⟩

theorem closing_mass (a : Crossing hx R) (h : a.2.val.2 = none) :
    q (some a) = 1 := by rw [← (dep_mass _).2,last_dep _ h]; simp [last,subdivide]

def weighted (x : Amount V) (s t : V) (w : Arc V → ℚ) (e : Arc V) : ℚ :=
  if outer x e then subdivide s t x e * w e else 0

theorem dep_sum (hx : PathFeasible s t x) (hr : Representatives x R) (w : Arc V → ℚ) :
    (∑ a : Option (Crossing hx R), q a * w (dep a)) = ∑ e, weighted x s t w e := by
  apply Fintype.sum_of_injective _ (dep_injective hx hr)
  · intro e hn
    by_cases h : outer x e
    · have h0 := le_of_not_gt (fun hp => hn (dep_range hx hr e h hp))
      simp [weighted,(le_antisymm h0 ((subdivide_feasible hx).nonneg e))]
    · exact ite_eq_right h
  · intro a
    rw [weighted,ite_eq_left (dep_mass _).1,(dep_mass _).2]

theorem arr_sum (hx : PathFeasible s t x) (hr : Representatives x R) (w : Arc V → ℚ) :
    (∑ a : Option (Crossing hx R), q a * w (arr a)) = ∑ e, weighted x s t w e := by
  rw [← dep_sum hx hr]
  obtain ⟨a,ha⟩ := closing_label hx hr
  rw [Fintype.sum_option,Fintype.sum_option,← sum_erase_add _ _ (mem_univ a),
    ← sum_erase_add (f := fun b => q (some b) * w (dep (some b))) _ (mem_univ a)]
  have he (b) (hb : b ∈ univ.erase a) : arr (some b) = dep (some b) := by
    refine ite_eq_right (fun h => (mem_erase.mp hb).1 (Option.some.inj ?_))
    exact dep_injective hx hr ((last_dep b h).trans (last_dep a ha).symm)
  rw [sum_congr rfl fun b hb => congrArg (fun e => q (some b) * w e) (he b hb)]
  rw [last_dep a ha,closing_mass a ha,arr,arr,ite_eq_left ha,dep,q]
  simp [add_left_comm,add_comm]

end ATSP.Path.Rooted
