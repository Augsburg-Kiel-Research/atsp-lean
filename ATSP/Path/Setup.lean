/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Regional
public import ATSP.Path.Reorient
public import ATSP.Path.GateBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The common scale-two deletion data for the path problem

The construction starts with any return plan on the true components.
It supplies a shared schedule, complementary splits, both stopping rules,
all gate allocations and an orientation satisfying the regional budget.
-/

@[expose] public section
namespace ATSP.Path.Rooted
open Finset Prices Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

noncomputable def unpaidTotal (P : ReturnPlan hx R) (Y : Shore {s,t} → ℚ) :=
  ∑ v : R, (componentMass x Y v.val - (P.middle v).covers Y)

noncomputable def returns (C : Chain hx R) (T : Table x Y) (d : Metrics x)
    (P : ReturnPlan hx R) (μ : ℚ) :=
  ∑ v : R, ((P.middle v).tolls Y + payment C d P.middle P.y v +
    (μ - 2) * T.diameter v.val)

theorem split_budget (C : Chain hx R) (T : Table x Y) (d : Metrics x)
    (P : ReturnPlan hx R) (μ B : ℚ) :
    gateBudget C T d P μ B = μ * price (toll Y) x + returns C T d P μ + B * unpaidTotal P Y := by
  rw [gateBudget,unpaidTotal,returns,mul_sum,add_assoc,← sum_add_distrib]

structure Setup (P : ReturnPlan hx R) (Y : Shore {s,t} → ℚ) where
  n : ℕ
  f : Fin n → Node (subdivide s t x) (prices x R Y)
  F : Control f (seed P)
  ordinary : ∀ i, (f i).Ordinary
  locate : Fin n → R
  inside : ∀ i, F.W i ⊆ embed (component x (locate i).val)
  L : Fin n → ℚ
  diam : ∀ i, Diameter (subdivide s t x) (prices x R Y) (f i).zone (f i).i (f i).j (L i)
  left : ∀ i, Allocation (subdivide s t x) (f i).zone (F.paidInput i) (F.e i)
  right : ∀ i, Allocation (Rank.rev (subdivide s t x)) (f i).zone
    ((opposite F).paidInput i) ((opposite F).e i)
  left_rules : ∀ i, F.Rules i (left i)
  right_rules : ∀ i, (opposite F).Rules i (right i)
  bound : expense F L + expense (opposite F) L ≤ 8 * unpaidTotal P Y

theorem setup_exists (hr : Representatives x R) (P : ReturnPlan hx R)
    (H : System (terminals s t) (arcCost c) x Y π) : Nonempty (Setup P Y) := by
  have sys := system hx H R
  obtain ⟨n,f,hf,ho⟩ := ordinary sys (seed P)
  obtain ⟨W,φ,m,sp,hm⟩ := hf.mass sys (subdivide_feasible hx) (seed_nonempty P)
  let F : Control f (seed P) :=
    ⟨hf,seed_nonempty P,subdivide_feasible hx,W,fun i => (hm i).1,φ,sp⟩
  choose v hv using owner_inside hr H.nonneg F
  choose L hd using fun i => (ho i).farthest
  choose p hp using F.allocation
  choose q hq using (opposite F).allocation
  refine ⟨n,f,F,ho,v,hv,L,hd,p,q,hp,hq,?_⟩
  rw [unpaidTotal,← weights hr P H hf]
  exact expense_pair F sys.nonneg ho hd

namespace Setup
variable {P : ReturnPlan hx R} (D : Setup P Y)

theorem located (i : Fin D.n) :
    (D.f i).zone ⊆ embed (component x (D.locate i).val) :=
  (D.F.owner i).2.1.trans (D.inside i)

theorem reversed_diameter (i : Fin D.n) :
    Diameter (Rank.rev (subdivide s t x)) (prices x R Y) (D.f i).zone
      (D.f i).j (D.f i).i (D.L i) := turn_diameter (D.diam i)

theorem sufficient :
    expense D.F D.L ≤ 4 * unpaidTotal P Y ∨ expense (opposite D.F) D.L ≤ 4 * unpaidTotal P Y := by
  by_contra! h
  linarith only [D.bound,h.1,h.2]

theorem budget (C : Chain hx R) (T : Table x Y) (d : Metrics x) :
    2 * price (toll Y) x + returns C T d P 2 +
      min (expense D.F D.L) (expense (opposite D.F) D.L) ≤ gateBudget C T d P 2 4 := by
  rw [split_budget]
  exact add_le_add_right (min_le_iff.mpr D.sufficient) _

end Setup
end ATSP.Path.Rooted
