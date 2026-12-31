/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Subdivision
public import ATSP.Path.ExteriorWalks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Boundary labels of a support component

A label records its true internal endpoint and an optional external endpoint.
The absent endpoint stands for one of the two terminal incidences.
Internal pairs are padded with zero mass. This convention handles the case
of a single strong component without any identification of terminals.
-/

@[expose] public section
namespace ATSP.Path
open Finset Rank Network

variable {V : Type*} [DecidableEq V]

abbrev Labels (S : Finset V) := S × Option V

def portWeight (S : Finset V) (u : V) (x : Amount V) : Labels S → ℚ
  | (i,none) => if i.val = u then 1 else 0
  | (i,some j) => if j ∈ S then 0 else x (j,i.val)

variable [Fintype V] {s t : V} {x : Amount V}

theorem portWeight_sum (S : Finset V) (u : V) (x : Amount V) :
    ∑ a, portWeight S u x a = incoming x S + (if u ∈ S then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,portWeight,sum_add_distrib]
  rw [sum_coe_sort S (fun i => if i = u then (1 : ℚ) else 0),sum_ite_eq']
  rw [add_comm]
  congr 1
  rw [sum_coe_sort S (fun i => ∑ j, if j ∈ S then 0 else x (j,i))]
  unfold incoming
  rw [show univ \ S = univ.filter (fun j => j ∉ S) by ext; simp]
  simp only [sum_filter,ite_not]

def ports (S : Finset V) (u : V) (x : Amount V) (hn : ∀ a, 0 ≤ x a)
    (ht : incoming x S + (if u ∈ S then 1 else 0) = 1) : Ports S (Labels S) where
  loc := Prod.fst
  mass := portWeight S u x
  nonneg := by
    rintro ⟨i,_|j⟩ <;> simp only [portWeight] <;> split <;>
      first | exact hn _ | exact zero_le_one | exact le_rfl
  unit := (portWeight_sum S u x).trans ht

theorem ports_eval (S : Finset V) (u : V) (x : Amount V) (hn : ∀ a, 0 ≤ x a)
    (ht : incoming x S + (if u ∈ S then 1 else 0) = 1) (i : S) :
    (ports S u x hn ht).atVertex i =
      (if i.val = u then 1 else 0) + ∑ j, if j ∈ S then 0 else x (j,i.val) := by
  rw [Ports.atVertex,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _) ?_]
  · simp [ports,Fintype.sum_option,portWeight]
  · intro j _ hj
    simp [ports,hj]

noncomputable def entryPorts (hx : PathFeasible s t x) (v : V) :
    Ports (component x v) (Labels (component x v)) :=
  ports _ s x hx.nonneg (entry_mass hx v)

noncomputable def exitPorts (hx : PathFeasible s t x) (v : V) :
    Ports (component x v) (Labels (component x v)) :=
  ports _ t (rev x) (fun _ => hx.nonneg _) (exit_mass hx v)

/-- Closing a component with its individual port labels gives exactly
the quotient of the circulation with the return arc subdivided. -/
theorem closed_project (hx : PathFeasible s t x) (v : V) :
    closed (entryPorts hx v) (exitPorts hx v) (interior (component x v) x) =
      project (collapse (component x v)) (subdivide s t x) := by
  funext a
  rcases a with ⟨_|i,_|j⟩
  · simp [closed,project]
  · rw [closed,entryPorts,ports_eval,projected_entry]
  · erw [closed,exitPorts,ports_eval,projected_exit]
    rfl
  · exact (projected_internal hx _ i j).symm

theorem closed_feasible (hx : PathFeasible s t x) (v : V) :
    TourFeasible (closed (entryPorts hx v) (exitPorts hx v) (interior (component x v) x)) := by
  rw [closed_project]
  exact project_feasible (subdivide_feasible hx) (collapse_surjective _)

/-- Lemma 18 directly on any component of any path-LP solution. Number
zero denotes the exterior. No assumptions about the relative locations
of vertices 1, 2 and 3 are needed. -/
theorem three_walks (hx : PathFeasible s t x) (v : V) (c : DirectedMetric V)
    (z : Fin 4 → component x v) :
    let S := component x v
    let P := entryPorts hx v
    let Q := exitPorts hx v
    let y := interior S x
    let w : S → S → ℚ := fun i j => c.cost i.val j.val
    ∃ (r : Labels S × Labels S → ℚ)
      (σ : Labels S × Labels S → Equiv.Perm (Fin 4))
      (walk : Labels S × Labels S → Fin 4 → List S),
      Coupling P.mass Q.mass r ∧ (∑ a, r a = 1) ∧ (∀ a i, σ a i ≠ i) ∧
      (∀ a i, SupportWalk y (site z (P.loc a.1) i) (site z (Q.loc a.2) (σ a i)) (walk a i)) ∧
      ∑ a, r a * (∑ i, charge w (site z (P.loc a.1) i) (walk a i)) ≤ price w y := by
  exact exterior_walks _ _ (closed_feasible hx v) (fun i j => c.cost i.val j.val)
    (fun _ _ => c.nonneg _ _) (restricted_strong (strong_component x v)) z (by decide)

end ATSP.Path
