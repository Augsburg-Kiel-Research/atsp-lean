/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Direction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing a marking with the seed in its own component

Subtract the seed color independently on every component. This produces
a marking disjoint from the entire deletion seed, even when the seed
colors differ between components.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

open Attachment
open scoped Classical

def marks (P : ReturnPlan hx R) (S : Finset V) : Finset (Option V) :=
  embed (univ.filter fun i => ∃ v : R, i ∈ component x v.val ∧
    ¬ (i ∈ S ↔ (P.middle v).start.val ∈ S))

variable {S : Finset V}

theorem mem_marks (hr : Representatives x R) {v : R} {i : V} (hi : i ∈ component x v.val) :
    some i ∈ marks P S ↔ ¬ (i ∈ S ↔ (P.middle v).start.val ∈ S) := by
  rw [marks,some_mem,mem_filter]
  constructor
  · rintro ⟨_,w,hw,h⟩
    have := same_component hr hw hi
    subst w
    exact h
  · exact fun h => ⟨mem_univ _,v,hi,h⟩

theorem transfer_marks (hr : Representatives x R) (P : ReturnPlan hx R) (v : R)
    {i j : Option V} (hi : i ∈ embed (component x v.val)) (hj : j ∈ embed (component x v.val))
    (h : i.getD t ∈ S ↔ j.getD t ∈ S) :
    i ∈ marks P S ↔ j ∈ marks P S := by
  cases i with
  | none => exact (none_out hi).elim
  | some i =>
    cases j with
    | none => exact (none_out hj).elim
    | some j =>
      change i ∈ S ↔ j ∈ S at h
      rw [mem_marks hr (v := v) (some_mem.mp hi),mem_marks hr (v := v) (some_mem.mp hj),h]

theorem uniform_seed (hr : Representatives x R)
    (hu : ∀ v, Uniform S (P.middle v).visits) :
    Uniform (marks P S) (seed P) := by
  intro i hi _ _ hm
  exfalso
  obtain ⟨v,hv,_⟩ : ∃ v : R, i ∈ embed (P.middle v).visits ∧ True := by
    rcases mem_insert.mp hi with rfl|hi
    · exact (none_out hm).elim
    obtain ⟨v,_,h⟩ := mem_biUnion.mp hi
    exact ⟨v,h,trivial⟩
  cases i with
  | none => exact none_out hm
  | some i =>
    have h := some_mem.mp hv
    have he := (mem_marks hr (v := v) (visits_inside (P.middle v) h)).mp hm
    have hs : (P.middle v).start.val ∈ (P.middle v).visits :=
      List.mem_toFinset.mpr List.mem_cons_self
    exact he ⟨hu v _ h _ hs,hu v _ hs _ h⟩

theorem uniform_component (hr : Representatives x R) (h : Uniform (marks P S) univ) (v : R) :
    Uniform S (component x v.val) := by
  have he (i) (hi : i ∈ component x v.val) : i ∈ S ↔ (P.middle v).start.val ∈ S := by
    by_contra hn
    have hm := (mem_marks hr (v := v) (P := P) hi).mpr hn
    exact none_out (h _ (mem_univ _) _ (mem_univ _) hm)
  exact fun i hi j hj => (he j hj).mpr ∘ (he i hi).mp

theorem component_expansion (h : Uniform S (component x s))
    {Z : Finset V} (hne : Z.Nonempty) (hz : Z ⊆ component x s) :
    Attachment.Expansion S (component x s) Z := by
  refine .layer (k := 0) (child := Fin.elim0) (seed := Fin.elim0) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) ?_
  intro _ A hA
  have ha : Uniform A (component x s) := by
    rcases hA with rfl|rfl
    · exact h
    · exact uniform_flip h
  obtain ⟨v,hv⟩ := hne
  refine ⟨0,⟨⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    ?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩⟩
  rintro ⟨u,hu,hm⟩
  exact .inl ⟨v,hv,ha _ hu _ (hz hv) hm⟩

theorem expansion (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x Y π)
    (B : Direction P Y) (hu : ∀ v, Uniform S (P.middle v).visits)
    (tr : Relaxed B.F (marks P S)) (v : R) :
    Attachment.Expansion S (component x v.val) (P.middle v).visits := by
  have hm := tr.uniform (directed_system hx H R B.o) (uniform_seed hr hu)
  exact component_expansion (uniform_component hr hm v)
    ⟨_,List.mem_toFinset.mpr List.mem_cons_self⟩ (visits_inside _)

end ATSP.Path.Rooted
