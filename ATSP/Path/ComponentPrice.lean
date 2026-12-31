/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.PortLabels
public import ATSP.Path.Tolls
public import ATSP.Path.Distances
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Price accounting across path support components

Charge each cut entry at its head. Positive shores lie in a single component,
so entries from outside pay twice the head half-price. Shifting that charge
to symmetric tolls gives precisely one port half-price at each end.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]
variable {s t : V} {x : Amount V} {R : Finset V}

theorem internal_shift (P : Ports V E) (Q : Ports V F) (hx : TourFeasible (closed P Q x))
    (c w : V → V → ℚ) (ψ : V → ℚ)
    (hc : ∀ i j, 0 < x (i,j) → c i j = w i j + ψ j - ψ i) :
    price c x = price w x + Q.mean ψ - P.mean ψ := by
  let φ : Option V → ℚ := (Option.elim · 0 ψ)
  have he := Cover.potential_sum φ (closed P Q x)
  rw [closed_price] at he
  simp only [hx.balance,mul_zero,sum_const_zero,neg_zero] at he
  change (∑ e, P.mass e * (ψ (P.loc e) - 0)) +
    (∑ f, Q.mass f * (0 - ψ (Q.loc f))) + price (fun i j => ψ j - ψ i) x = 0 at he
  simp only [zero_sub,sub_zero,mul_neg,sum_neg_distrib] at he
  have eq : price c x = price w x + price (fun i j => ψ j - ψ i) x := by
    rw [price,price,price,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hn : 0 ≤ x (i,j) := hx.nonneg (some i,some j)
    rcases hn.eq_or_lt with hz|hp
    · simp [← hz]
    rw [hc _ _ hp]
    ring
  unfold Ports.mean
  linarith

structure Representatives (x : Amount V) (R : Finset V) : Prop where
  unique : Set.InjOn (component x) R
  all : ∀ i, ∃ v ∈ R, i ∈ component x v

theorem representatives (x : Amount V) : ∃ R, Representatives x R := by
  obtain ⟨R,_,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := component x) Set.univ (univ.image (component x)) (by
      intro A h
      obtain ⟨v,_,hv⟩ := mem_image.mp h
      exact ⟨v,Set.mem_univ _,hv⟩)
  refine ⟨R,hi,fun i => ?_⟩
  have h : component x i ∈ R.image (component x) := he.symm ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨v,hv,heq⟩ := mem_image.mp h
  exact ⟨v,hv,heq.symm ▸ self_component x i⟩

theorem Representatives.sum (h : Representatives x R) (f : V → ℚ) :
    ∑ v ∈ R, ∑ i ∈ component x v, f i = ∑ i, f i := by
  have hs : (R : Set V).PairwiseDisjoint (component x) := by
    intro v hv u hu hne
    exact disjoint_left.mpr fun i hi hi' =>
      hne (h.unique hv hu ((component_eq hi).symm.trans (component_eq hi')))
  have he : R.biUnion (component x) = univ :=
    eq_univ_iff_forall.mpr fun i => mem_biUnion.mpr (h.all i)
  rw [← sum_biUnion hs,he]

/-- Restrict both endpoints to the indicated set. -/
def restrictCost (C : Finset V) (w : V → V → ℚ) (i j : C) : ℚ := w i.val j.val

omit [Fintype V] [DecidableEq V] in
theorem restrict_price (C : Finset V) (w : V → V → ℚ) (x : Amount V) :
    price (restrictCost C w) (interior C x) =
      ∑ i ∈ C, ∑ j ∈ C, w i j * x (i,j) := by
  unfold price restrictCost interior
  rw [sum_coe_sort C (fun i => ∑ j : C, w i j.val * x (i,j.val))]
  exact sum_congr rfl fun i _ => sum_coe_sort _ (fun j => w i j * x (i,j))

noncomputable def innerCost (x : Amount V) (c : DirectedMetric V) (v : V) :=
  price (restrictCost (component x v) c.cost) (interior (component x v) x)

theorem inner_sum (hr : Representatives x R) (hx : PathFeasible s t x) (c : DirectedMetric V) :
    ∑ v ∈ R, innerCost x c v ≤ price c.cost x := by
  rw [price,← hr.sum (fun i => ∑ j, c.cost i j * x (i,j))]
  refine sum_le_sum fun v _ => ?_
  rw [innerCost,restrict_price]
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun j _ _ => mul_nonneg (c.nonneg _ _) (hx.nonneg _)

variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

theorem shore_inside (H : System (terminals s t) (arcCost c) x Y π)
    {A} (ha : 0 < Y A) {v i : V} (h : i ∈ A.val) (hv : i ∈ component x v) :
    A.val ⊆ component x v := by
  intro j hj
  rw [← component_eq hv,mem_component]
  have hh : (fun a b => a ∈ A.val ∧ b ∈ A.val ∧ 0 < x (a,b)) ≤
      (fun a b => 0 < x (a,b)) := fun _ _ he => he.2.2
  exact ⟨Relation.ReflTransGen.mono hh j i (H.strong _ ha j hj i h),
    Relation.ReflTransGen.mono hh i j (H.strong _ ha i h j hj)⟩

def entryPrice (Y : Shore {s,t} → ℚ) (j i : V) :=
  ∑ A, Y A * enters A.val (j,i)

theorem cross_price (H : System (terminals s t) (arcCost c) x Y π)
    {v i j : V} (h : i ∈ component x v) (hj : j ∉ component x v) :
    entryPrice Y j i = 2 * halfPrice Y i := by
  rw [entryPrice,halfPrice,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rcases (H.nonneg A).eq_or_lt with hz|hp
  · simp [← hz]
  by_cases hi : i ∈ A.val
  · have hn : j ∉ A.val := fun hh => hj (shore_inside H hp hi h hh)
    simp [enters,hi,hn]
    ring
  · simp [enters,hi]

noncomputable def componentMass (x : Amount V) (Y : Shore {s,t} → ℚ) (v : V) :=
  ∑ A, if A.val ⊆ component x v then Y A else 0

theorem head_price (H : System (terminals s t) (arcCost c) x Y π) (v : V) :
    componentMass x Y v =
      ∑ i ∈ component x v, ∑ j, entryPrice Y j i * x (j,i) := by
  simp only [componentMass,entryPrice,sum_mul]
  rw [sum_comm (s := component x v)]
  simp_rw [sum_comm (s := component x v)]
  rw [sum_comm (s := univ (α := V))]
  refine sum_congr rfl fun A _ => ?_
  rcases (H.nonneg A).eq_or_lt with hz|hp
  · simp [← hz]
  by_cases h : A.val ⊆ component x v
  · rw [ite_eq_left h]
    have he := incoming_eq x A.val
    rw [Fintype.sum_prod_type,H.tight _ hp] at he
    calc
      Y A = Y A * (∑ j, ∑ i, x (j,i) * enters A.val (j,i)) := by rw [he,mul_one]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum,← sum_subset (subset_univ (component x v)) (by
          intro i _ hi
          have hn : i ∉ A.val := fun ha => hi (h ha)
          simp [enters,hn])]
        exact sum_congr rfl fun _ _ => by ring
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun j _ => sum_eq_zero fun i hi => ?_
    have hn : i ∉ A.val := fun ha => h (shore_inside H hp ha hi)
    simp [enters,hn]


theorem mass_sum (hr : Representatives x R) (H : System (terminals s t) (arcCost c) x Y π) :
    ∑ v ∈ R, componentMass x Y v = ∑ A, Y A := by
  unfold componentMass
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rcases (H.nonneg A).eq_or_lt with hz | hp
  · simp [← hz]
  obtain ⟨i,hi⟩ := A.property.1
  obtain ⟨v,hv,he⟩ := hr.all i
  rw [sum_eq_single_of_mem v hv,ite_eq_left (shore_inside H hp hi he)]
  intro j hj hn
  exact ite_eq_right fun h =>
    hn (hr.unique hj hv ((component_eq (h hi)).symm.trans (component_eq he)))

theorem entry_mean (hx : PathFeasible s t x) (v : V) (w : V → ℚ) (hz : w s = 0) :
    (entryPorts hx v).mean (fun i => w i.val) =
      ∑ i ∈ component x v, ∑ j ∈ univ \ component x v, w i * x (j,i) := by
  let C := component x v
  rw [Ports.mean,← Ports.eval (entryPorts hx v) (fun i => w i.val)]
  simp only [entryPorts,ports_eval]
  rw [sum_coe_sort C (fun i => w i * ((if i = s then 1 else 0) +
    ∑ j, if j ∈ C then 0 else x (j,i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add,mul_sum,show w i * (if i = s then 1 else 0) = 0 by
    by_cases h : i = s <;> simp [h,hz],zero_add]
  rw [show univ \ component x v = univ.filter (fun j => j ∉ C) by ext; simp [C]]
  simp [sum_filter,mul_ite]

noncomputable def fee (hx : PathFeasible s t x) (Y : Shore {s,t} → ℚ) (v : V) :=
  (entryPorts hx v).mean (fun i => halfPrice Y i.val) +
    (exitPorts hx v).mean (fun i => halfPrice Y i.val)

theorem mass_eq (hx : PathFeasible s t x) (H : System (terminals s t) (arcCost c) x Y π)
    (v : V) :
    componentMass x Y v = price (restrictCost (component x v) (toll Y))
      (interior (component x v) x) + fee hx Y v := by
  let C := component x v
  let h (i : C) := halfPrice Y i.val
  have he := internal_shift _ _ (closed_feasible hx v)
    (restrictCost C (entryPrice Y)) (restrictCost C (toll Y)) h
    (fun i j _ => (toll_eq _ _ _).symm)
  have hc : componentMass x Y v =
      price (restrictCost C (entryPrice Y)) (interior C x) + 2 * (entryPorts hx v).mean h := by
    rw [head_price H,restrict_price,sum_comm (s := C) (t := C)]
    rw [show (entryPorts hx v).mean h = _ from
      entry_mean hx v (halfPrice Y) (halfPrice_zero _ (by simp))]
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_sdiff (subset_univ C) (f := fun j => entryPrice Y j i * x (j,i)),add_comm,mul_sum]
    refine congrArg₂ (· + ·) rfl ?_
    exact sum_congr rfl fun j hj => by
      rw [cross_price H hi (mem_sdiff.mp hj).2,mul_assoc]
  change componentMass x Y v = price (restrictCost C (toll Y)) (interior C x) +
    ((entryPorts hx v).mean h + (exitPorts hx v).mean h)
  linarith

end ATSP.Path
