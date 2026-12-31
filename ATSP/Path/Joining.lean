/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Candidates
public import ATSP.Network.Lifting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Joining internally connected components after rounding

There must be a forward crossing of every proper prefix by divergence.
An arc of the original support cannot skip a component. Thus any marked
union of whole components with no crossing contains the source or is empty.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices Network Attachment Cslib.Algorithms.Lean.TSP

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s t : V} {x z : Amount V} {R : Finset V} {hx : PathFeasible s t x}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

theorem Pair.proper {L : Fin 2 → List V} (h : Pair x Y L) (hx : PathFeasible s t x)
    {A} (hp : 0 < Y A) (v : V) : A.val ≠ component x v := by
  intro eq
  have hn (i : Fin 2) : ¬ Disjoint (s :: L i).toFinset A.val := by
    obtain ⟨j,hj,hv⟩ := meets_component hx v (h.walk i)
    exact not_disjoint_iff.mpr ⟨j,List.mem_toFinset.mpr hj,eq.symm ▸ hv⟩
  exact (h.disjoint A hp).elim (hn 0) (hn 1)

theorem boundary_div (hb : Boundary s t z) (S : Finset V) :
    outgoing z S - incoming z S =
      (if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0) := by
  rw [← sum_div]
  unfold Boundary at hb
  simp only [hb,sum_sub_distrib,sum_ite_eq']

/-- The selected graph contains exactly one forward arc across each
proper prefix, counting multiplicity. -/
theorem prefix_unit (hx : PathFeasible s t x) (hb : Boundary s t z)
    (hn : ∀ a, 0 ≤ z a) (hs : ∀ a, 0 < z a → 0 < x a)
    (v : V) (hv : s ∉ component x v) : outgoing z (older x v) = 1 := by
  have h₁ : s ∈ older x v :=
    mem_older.mpr ⟨from_source hx v,fun h => hv (mem_component.mpr ⟨from_source hx v,h⟩)⟩
  have h₂ : t ∉ older x v := fun h => (mem_older.mp h).2 (to_sink hx v)
  have he : incoming z (older x v) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
    exact le_antisymm (le_of_not_gt fun h => (mem_sdiff.mp hi).2
      (older_closed (hs _ h) hj)) (hn _)
  have eq := boundary_div hb (older x v)
  rwa [he,sub_zero,ite_eq_left h₁,ite_eq_right h₂,sub_zero] at eq

omit [Fintype V] [DecidableEq V] in
private theorem positive_summand {S : Finset V} {f : V → ℚ} (h : 0 < ∑ i ∈ S, f i) :
    ∃ i ∈ S, 0 < f i := by
  by_contra! hn
  exact h.not_ge (sum_nonpos hn)

theorem join_closed (hx : PathFeasible s t x) (hb : Boundary s t z)
    (hn : ∀ a, 0 ≤ z a) (hs : ∀ a, 0 < z a → 0 < x a)
    {S : Finset V} (hc : Closed z S) (hu : ∀ v, Uniform S (component x v))
    (hne : S.Nonempty) : s ∈ S := by
  by_contra h
  obtain ⟨v,hv,hmin⟩ := exists_min_image S (fun i => (older x i).card) hne
  have h₁ : s ∉ component x v := fun hh => h (hu v v (self_component x v) s hh hv)
  have hp : 0 < outgoing z (older x v) := by rw [prefix_unit hx hb hn hs v h₁]; exact zero_lt_one
  obtain ⟨i,hi,hpos⟩ := positive_summand hp
  obtain ⟨j,hj,he⟩ := positive_summand hpos
  have hjv := no_skip hx (hs _ he) hi (mem_sdiff.mp hj).2
  have hsi := (hc i j he).mpr (hu v v (self_component x v) j hjv hv)
  have hji : j ∉ component x i := by
    intro hij
    have eq := (component_eq hij).symm.trans (component_eq hjv)
    exact component_ne_older (eq ▸ self_component x i) hi
  have st : Step x s t i v := Or.inr ⟨i,j,self_component x i,hjv,hji,hs _ he⟩
  have ht := boundary_source hx (self_component x i) hji (hs _ he)
  exact (st.strict ht).not_ge (hmin i hsi)

theorem terminal_tolls (H : System (terminals s t) (arcCost c) x Y π)
    (hb : Boundary s t z) (hn : ∀ a, 0 ≤ z a) (hs : ∀ a, 0 < z a → 0 < x a) :
    price c.cost z = price (toll Y) z - (π t - π s) := by
  have he := Cover.potential_sum (potential Y π) z
  unfold Boundary at hb
  simp only [hb,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq',
    mem_univ,ite_true] at he
  rw [show potential Y π s = -π s by
    rw [potential,halfPrice_zero _ (by simp),zero_sub],
    show potential Y π t = -π t by
      rw [potential,halfPrice_zero _ (by simp),zero_sub]] at he
  have ht : price c.cost z = price (toll Y) z +
      price (fun i j => potential Y π j - potential Y π i) z := by
    rw [price,price,price,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases (hn (i,j)).eq_or_lt with hz|hp
    · simp [← hz]
    rw [arc_cost H (hs _ hp),← add_mul,add_sub_assoc]
  linarith

/-- Sufficient local conditions on the integral network after deleting
the closing arc. A seed is the support of the compulsory middle walk. -/
structure Joined (x z : Amount V) (s t : V) (R : Finset V)
    (seed : R → Finset V) : Prop where
  integral : Multiplicities z
  boundary : Boundary s t z
  support : ∀ a, 0 < z a → 0 < x a
  lift : ∀ S, Closed z S → ∀ v : R, Uniform S (seed v) ∧
    Expansion S (component x v.val) (seed v)

theorem Joined.path {seed : R → Finset V} (h : Joined x z s t R seed)
    (hr : Representatives x R) (hx : PathFeasible s t x)
    (H : System (terminals s t) (arcCost c) x Y π) :
    ∃ ys, Hamiltonian s t ys ∧ walkCost c.cost s ys t ≤ price (toll Y) z - (π t - π s) := by
  have hv : ∀ i : V, i ∈ (univ : Finset V).toList := fun i => mem_toList.mpr (mem_univ i)
  have cut (S : Finset V) (ne : S.Nonempty) (h₁ : s ∉ S) (h₂ : t ∉ S) :
      0 < incoming z S := by
    by_contra! hle
    have hi := le_antisymm hle (sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.integral.nonneg _)
    have ho := boundary_div h.boundary S
    rw [hi,sub_zero,ite_eq_right h₁,ite_eq_right h₂,sub_zero] at ho
    have hc := closed_of_no_entry h.integral.nonneg ho hi
    apply h₁
    refine join_closed hx h.boundary h.integral.nonneg h.support hc (fun i => ?_) ne
    obtain ⟨v,hv',hi'⟩ := hr.all i
    rw [component_eq hi']
    obtain ⟨hs,he⟩ := h.lift S hc ⟨v,hv'⟩
    exact he.lift hs
  obtain ⟨ys,hy,hcost⟩ := (euler_spec hv h.integral h.boundary cut).hamiltonian
  exact ⟨ys,hy,(hcost c).trans_eq (terminal_tolls H h.boundary h.integral.nonneg h.support)⟩

end ATSP.Path
