/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Markers
public import ATSP.Deletion.Control
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The compulsory middle walks as the common deletion seed -/

@[expose] public section
namespace ATSP.Path.Rooted
open Finset Prices Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def seed (P : ReturnPlan hx R) : Finset (Option V) :=
  insert none (univ.biUnion (fun v => embed (P.middle v).visits))

theorem seed_nonempty (P : ReturnPlan hx R) : (seed P).Nonempty :=
  ⟨none,mem_insert_self _ _⟩

theorem seed_marks (P : ReturnPlan hx R) (v : R) :
    ¬ Disjoint (embed (component x v.val)) (seed P) := by
  let i := (P.middle v).start
  have he : i.val ∈ (P.middle v).visits := List.mem_toFinset.mpr List.mem_cons_self
  exact not_disjoint_iff.mpr ⟨some i.val,some_mem.mpr i.property,
    mem_insert_of_mem (mem_biUnion.mpr ⟨v,mem_univ _,some_mem.mpr he⟩)⟩

theorem visits_inside {v : V} (m : Middle x v) : m.visits ⊆ component x v :=
  fun i hi => m.route.stays i (List.mem_toFinset.mp hi)

omit [DecidableEq V] in
theorem same_component (hr : Representatives x R) {v w : R} {i : V}
    (hv : i ∈ component x v.val) (hw : i ∈ component x w.val) : v = w :=
  Subtype.ext (hr.unique v.property w.property ((component_eq hv).symm.trans (component_eq hw)))

theorem seed_disjoint (hr : Representatives x R) (P : ReturnPlan hx R)
    {A : Finset V} {v : R} (ha : A ⊆ component x v.val) :
    Disjoint (embed A) (seed P) ↔ Disjoint (P.middle v).visits A := by
  constructor
  · intro h
    exact disjoint_left.mpr fun i hi hi' => disjoint_left.mp h (some_mem.mpr hi')
      (mem_insert_of_mem (mem_biUnion.mpr ⟨v,mem_univ _,some_mem.mpr hi⟩))
  · intro h
    apply disjoint_left.mpr
    rintro (_|i) hi hs
    · exact none_out hi
    have hh := some_mem.mp hi
    have hp := (mem_insert.mp hs).resolve_left (by simp)
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hp
    have he := same_component hr (v := v) (w := w) (ha hh) (visits_inside (P.middle w)
      (some_mem.mp hw))
    subst w
    exact disjoint_left.mp h (some_mem.mp hw) hh

def unpaid (P : ReturnPlan hx R) (A : Region V) : ℚ := if Disjoint A.val (seed P) then 1 else 0

theorem unpaid_step (P : ReturnPlan hx R) (Y : Shore {s,t} → ℚ) :
    (∑ A, prices x R Y A) - paid (prices x R Y) (seed P) =
      ∑ A, Y A * unpaid P (mark A.val A.property.1) := by
  have he : (∑ A, prices x R Y A) - paid (prices x R Y) (seed P) =
      ∑ A, prices x R Y A * unpaid P A := by
    unfold paid Cover.Marks.covered
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    by_cases h : Disjoint A.val (seed P) <;> simp [Cover.Marks.met,unpaid,h]
  rw [he,dot]
  have zero (v : R) : unpaid P (mark (component x v.val) ⟨v.val,self_component x v.val⟩) = 0 :=
    ite_eq_right (seed_marks P v)
  rw [sum_eq_zero (s := (univ : Finset R)) (fun v _ => zero v),add_zero]

theorem unpaid_eq (hr : Representatives x R) (P : ReturnPlan hx R)
    (H : System (terminals s t) (arcCost c) x Y π) :
    (∑ A, prices x R Y A) - paid (prices x R Y) (seed P) =
      ∑ v : R, (componentMass x Y v.val - (P.middle v).covers Y) := by
  rw [unpaid_step]
  simp only [componentMass,Middle.covers,coverage,← sum_sub_distrib]
  rw [sum_comm (s := (univ : Finset R))]
  refine sum_congr rfl fun A _ => ?_
  rcases (H.nonneg A).eq_or_lt with hz | hp
  · simp [← hz]
  obtain ⟨i,hi⟩ := A.property.1
  obtain ⟨u,hu,hi'⟩ := hr.all i
  let v : R := ⟨u,hu⟩
  have hv : A.val ⊆ component x v.val := shore_inside H hp hi hi'
  rw [sum_eq_single_of_mem v (mem_univ _) ?_,ite_eq_left hv]
  · have eq := seed_disjoint hr P hv
    change Y A * (if Disjoint (embed A.val) (seed P) then 1 else 0) =
      Y A - Y A * (if Disjoint (P.middle v).visits A.val then 0 else 1)
    by_cases h : Disjoint (P.middle v).visits A.val <;> simp [eq,h]
  · intro w _ hn
    have hd : Disjoint (component x w.val) A.val :=
      disjoint_left.mpr fun j hj hj' => hn (same_component hr hj (hv hj'))
    have hs : ¬ A.val ⊆ component x w.val := fun ha => disjoint_left.mp hd (ha hi) hi
    rw [ite_eq_right hs,hit_of_disjoint (P.middle w).route hd,mul_zero,sub_zero]

theorem marker_retained (P : ReturnPlan hx R) (hn : ∀ A, 0 ≤ Y A) (v : R) :
    embed (component x v.val) ∈ retained (prices x R Y) (seed P) :=
  mem_retained.mpr (.inr ⟨_,marker_positive hn x v,seed_marks P v,rfl⟩)

theorem weights (hr : Representatives x R) (P : ReturnPlan hx R)
    (H : System (terminals s t) (arcCost c) x Y π) {n : ℕ}
    {f : Fin n → Node (subdivide s t x) (prices x R Y)}
    (hf : Schedule (subdivide s t x) (prices x R Y) (seed P) f) :
    ∑ i, (f i).A = ∑ v : R, (componentMass x Y v.val - (P.middle v).covers Y) :=
  hf.identity.trans (unpaid_eq hr P H)

end ATSP.Path.Rooted
