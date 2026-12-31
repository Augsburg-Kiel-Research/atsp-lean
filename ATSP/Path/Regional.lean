/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Seeded
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact prices in each real component of the subdivided network

The added markers are retained throughout the deletion schedule. Every
deletion region, including its whole owner, lies in a single component.
Projection of an internal walk preserves both support and price.
-/

@[expose] public section
namespace ATSP.Path.Rooted
open Finset Prices Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

theorem internal_toll (Y : Shore {s,t} → ℚ) (R : Finset V) {i j v : V}
    (hi : i ∈ component x v) (hj : j ∈ component x v) :
    toll (prices x R Y) (some i) (some j) = toll Y i j := by
  let δ (A : Region V) := (enters A.val (some i,some j) + enters A.val (some j,some i)) / 2
  have hz (w : R) : δ (mark (component x w.val) ⟨_,self_component x w.val⟩) = 0 := by
    have e : component x i = component x j := (component_eq hi).trans (component_eq hj).symm
    have h : i ∈ component x w.val ↔ j ∈ component x w.val := by
      exact ⟨fun h => ((component_eq h).symm ▸ e.symm ▸ self_component x j),
        fun h => ((component_eq h).symm ▸ e ▸ self_component x i)⟩
    simp [δ,mark,enters,h]
  have he := dot x R Y δ
  rw [sum_eq_zero (s := (univ : Finset R)) (fun w _ => hz w),add_zero] at he
  simpa only [δ,mark,enters,some_mem,← mul_div_assoc,toll] using he

theorem project (Y : Shore {s,t} → ℚ) (R : Finset V) {i j v : V} {l : List (Option V)}
    (h : Route (subdivide s t x) (embed (component x v)) (some i) (some j) l) :
    ∃ m, l = m.map some ∧ Route x (component x v) i j m ∧
      Network.charge (toll (prices x R Y)) (some i) l = Network.charge (toll Y) i m := by
  induction l generalizing i with
  | nil =>
    have e : some i = some j := h.walk.2
    have he := Option.some.inj e
    subst i
    exact ⟨[],rfl,⟨⟨List.isChain_singleton _,rfl⟩,by simp [some_mem.mp h.start]⟩,rfl⟩
  | cons a l ih =>
    cases a with
    | none => exact (none_out h.tail.start).elim
    | some a =>
      obtain ⟨m,rfl,hm,he⟩ := ih h.tail
      have hi := some_mem.mp h.start
      refine ⟨a :: m,rfl,hm.cons hi h.walk.1.rel,?_⟩
      rw [Network.charge,Network.charge,internal_toll _ _ hi hm.start,he]

variable {n : ℕ} {P : ReturnPlan hx R}
variable {f : Fin n → Node (subdivide s t x) (prices x R Y)}

theorem inside (hr : Representatives x R) (hn : ∀ A, 0 ≤ Y A)
    (hf : Schedule (subdivide s t x) (prices x R Y) (seed P) f)
    (i : Fin n) : ∃ v : R, (f i).zone ⊆ embed (component x v.val) := by
  obtain ⟨u,hu⟩ := (f i).block.inhabited
  cases u with
  | none => exact (disjoint_left.mp (f i).block.disjoint hu
      (hf.subset i (mem_insert_self _ _))).elim
  | some u =>
    obtain ⟨v,hv,hu'⟩ := hr.all u
    let a : R := ⟨v,hv⟩
    refine ⟨a,fun j hj => (f i).block.uniform _ (marker_positive hn x a) ?_ _ hu _ hj
      (some_mem.mpr hu')⟩
    exact fun hd => seed_marks P a (Disjoint.mono_right (hf.subset i) hd)

theorem owner_inside (hr : Representatives x R) (hn : ∀ A, 0 ≤ Y A)
    (F : Control f (seed P)) (i : Fin n) :
    ∃ v : R, F.W i ⊆ embed (component x v.val) := by
  obtain ⟨v,hv⟩ := inside hr hn F.schedule i
  exact ⟨v,(F.owner i).2.2 _ (retained_mono _ (F.schedule.subset i)
    (marker_retained P hn v)) hv⟩

end ATSP.Path.Rooted
