/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.ReturnPlan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Realization of the two kinds of return gates

Each compulsory gate has true arm costs and realizes every vertex of
the seed, independently of the two labels chosen when rounding. Optional
gates use a table path and are charged the component diameter.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Network

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {v : V}

omit [Fintype V] [DecidableEq V] in
theorem SupportWalk.lift {S : Finset V} {i j : S} {l : List S}
    (h : SupportWalk (interior S x) i j l) (w : V → V → ℚ) :
    Route x S i.val j.val (l.map Subtype.val) ∧
    charge (restrictCost S w) i l = charge w i.val (l.map Subtype.val) := by
  induction l generalizing i with
  | nil =>
    have e : i = j := h.2
    subst j
    exact ⟨⟨⟨List.isChain_singleton _,rfl⟩,by simp [i.property]⟩,rfl⟩
  | cons u l ih =>
    obtain ⟨hr,he⟩ := ih (i := u) ⟨h.1.tail,h.2⟩
    rw [List.map_cons]
    exact ⟨hr.cons i.property h.1.rel,congrArg (w i.val u.val + ·) he⟩

theorem Internal.leg (hd : Internal Y d) (v : V) (i j : component x v) :
    ∃ l, Route x (component x v) i.val j.val l ∧
      charge (toll Y) i.val l = (d v).cost i j := by
  obtain ⟨l,hl,hcost⟩ := (hd v).attain i j
  obtain ⟨hr,he⟩ := hl.lift (toll Y)
  exact ⟨_,hr,he.symm.trans hcost⟩

theorem Middle.realize (m : Middle x v) (hd : Internal Y d) (i j : component x v) :
    ∃ l, Route x (component x v) i.val j.val l ∧
      m.visits ⊆ (i.val :: l).toFinset ∧
      charge (toll Y) i.val l = (d v).cost i m.start + m.tolls Y + (d v).cost m.stop j := by
  obtain ⟨l,hl,el⟩ := hd.leg v i m.start
  obtain ⟨r,hr,er⟩ := hd.leg v m.stop j
  refine ⟨_,(hl.append m.route).append hr,?_,?_⟩
  · intro u hu
    apply List.mem_toFinset.mpr
    rw [← List.cons_append,← List.cons_append]
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    rcases List.mem_cons.mp (List.mem_toFinset.mp hu) with e|h
    · exact Or.inl (e.symm ▸ List.mem_of_getLast? hl.last)
    · exact Or.inr h
  · rw [(hl.append m.route).walk.charge_append,hl.walk.charge_append,el,er]
    rfl

theorem Table.optional (T : Table x Y) (hd : Internal Y d) (hn : ∀ A, 0 ≤ Y A)
    (v : V) (i j : component x v) :
    ∃ l, Route x (component x v) i.val j.val l ∧ charge (toll Y) i.val l ≤ T.diameter v := by
  have hr := (T.route v (i,j)).route
  have he := (T.cost_bounds hd hn v (i,j)).2.trans (T.bound v _)
  rw [T.start,T.stop] at hr
  rw [Middle.tolls,T.start] at he
  exact ⟨_,hr,he⟩

namespace ReturnPlan

variable (P : ReturnPlan hx R)

noncomputable def physical (v : R) (a : Exits hx v.val) :=
  2 * (exitPorts hx v.val).trim.mass a - P.y v a

noncomputable def extra (hx : PathFeasible s t x) (σ : ℚ) (v : R) (a : Exits hx v.val) :=
  (σ - 2) * (exitPorts hx v.val).trim.mass a

theorem allocation {σ : ℚ} (hl : 2 ≤ σ) (hu : σ ≤ 3) (v : R) :
    (∀ a, 0 ≤ P.physical v a ∧ 0 ≤ extra hx σ v a ∧
      P.physical v a + P.y v a + extra hx σ v a = σ * (exitPorts hx v.val).trim.mass a) ∧
    (∑ a, P.physical v a) = 1 ∧ (∑ a, P.y v a) = 1 ∧
    (∑ a, extra hx σ v a) = σ - 2 ∧ σ - 2 ≤ 1 := by
  refine ⟨fun a => ?_,?_,(P.feasible v).unit,?_,by linarith⟩
  · refine ⟨sub_nonneg.mpr ((P.feasible v).capacity a),
      mul_nonneg (sub_nonneg.mpr hl) ((exitPorts hx v.val).trim.nonneg a),?_⟩
    unfold physical extra
    ring
  · simp only [physical,sum_sub_distrib,← mul_sum,(P.feasible v).unit,Ports.unit]
    linarith
  · simp only [extra,← mul_sum,Ports.unit,mul_one]

theorem closing (v : R) (ht : t ∈ component x v.val) (a : Exits hx v.val) :
    P.physical v a = 1 ∧ P.y v a = 1 := by
  have single (b : Exits hx v.val) : b = a := by
    have none (i : Exits hx v.val) : i.val.2 = none := by
      rcases exit_cases hx v.val i with h|⟨j,_,hj,he⟩
      · exact h.2
      · exact (boundary_source hx i.val.1.property hj he ht).elim
    exact Subtype.ext (Prod.ext (Subtype.ext ((exit_fixed hx ht b).trans (exit_fixed hx ht a).symm))
      ((none b).trans (none a).symm))
  have eq (f : Exits hx v.val → ℚ) : (∑ b, f b) = f a :=
    sum_eq_single_of_mem a (mem_univ _) (fun b _ hn => (hn (single b)).elim)
  have he := P.allocation (σ := 2) le_rfl (by decide) v
  exact ⟨(eq _).symm.trans he.2.1,(eq _).symm.trans he.2.2.1⟩

end ReturnPlan
end ATSP.Path
