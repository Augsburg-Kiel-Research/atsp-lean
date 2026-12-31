/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.LP.Path
public import ATSP.LP.Laminar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-! # The chain of support components of a feasible path (Appendix G.3)

Consider the strict predecessors of one component. No arc enters this
prefix. Every arc entering the component leaves the prefix, so its unit
requirement consumes the entire prefix cut. This proves that positive arcs
cannot skip components without decomposing the rational path into walks.
-/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*}

abbrev Reaches (x : Amount V) : V → V → Prop :=
  Relation.ReflTransGen (fun i j => 0 < x (i,j))

variable [Fintype V]

noncomputable def component (x : Amount V) (v : V) : Finset V := by
  classical
  exact univ.filter fun u => Reaches x u v ∧ Reaches x v u

noncomputable def older (x : Amount V) (v : V) : Finset V := by
  classical
  exact univ.filter fun u => Reaches x u v ∧ ¬Reaches x v u

variable {x : Amount V} {s t u v w : V}

theorem mem_component : u ∈ component x v ↔ Reaches x u v ∧ Reaches x v u := by
  simp [component]

theorem mem_older : u ∈ older x v ↔ Reaches x u v ∧ ¬Reaches x v u := by
  simp [older]

theorem self_component (x : Amount V) (v : V) : v ∈ component x v :=
  mem_component.mpr ⟨.refl,.refl⟩

theorem component_ne_older (h : u ∈ component x v) : u ∉ older x v :=
  fun ho => (mem_older.mp ho).2 (mem_component.mp h).2

theorem component_eq (h : u ∈ component x v) : component x u = component x v := by
  obtain ⟨hu,hv⟩ := mem_component.mp h
  ext i
  simp only [mem_component]
  exact ⟨fun ⟨a,b⟩ => ⟨a.trans hu,hv.trans b⟩,fun ⟨a,b⟩ => ⟨a.trans hv,hu.trans b⟩⟩

theorem enter_older (h : 0 < x (u,w)) (hw : w ∈ component x v)
    (hu : u ∉ component x v) : u ∈ older x v := by
  have huv : Reaches x u v := Relation.ReflTransGen.head h (mem_component.mp hw).1
  exact mem_older.mpr ⟨huv,fun hvu => hu (mem_component.mpr ⟨huv,hvu⟩)⟩

theorem older_closed (h : 0 < x (u,w)) (hw : w ∈ older x v) : u ∈ older x v := by
  obtain ⟨hwv,hvw⟩ := mem_older.mp hw
  exact mem_older.mpr ⟨Relation.ReflTransGen.head h hwv,fun hvu => hvw (hvu.tail h)⟩

theorem strong_component (x : Amount V) (v : V) : Strong x (component x v) := by
  intro i hi j hj
  have hr : Reaches x i j := (mem_component.mp hi).1.trans (mem_component.mp hj).2
  induction hr with
  | refl => exact .refl
  | @tail k j hik hkj ih =>
    have hk : k ∈ component x v := mem_component.mpr
      ⟨Relation.ReflTransGen.head hkj (mem_component.mp hj).1,(mem_component.mp hi).2.trans hik⟩
    exact (ih hk).tail ⟨hk,hj,hkj⟩

omit [Fintype V] in
theorem restricted_strong {S : Finset V} (hs : Strong x S) (i j : S) :
    Relation.ReflTransGen (fun u v : S => 0 < x (u.val,v.val)) i j := by
  obtain ⟨j,hj⟩ := j
  have hr := hs i.val i.property j hj
  induction hr with
  | refl => exact .refl
  | @tail k j _ hkj ih => exact (ih hkj.1).tail hkj.2.2

variable [DecidableEq V]

theorem cut_div (hx : PathFeasible s t x) (S : Finset V) :
    outgoing x S - incoming x S =
      (if s ∈ S then 1 else 0) - (if t ∈ S then 1 else 0) := by
  rw [← sum_div]
  simp only [hx.balance,sum_sub_distrib,sum_ite_eq']

private theorem no_entry (hx : PathFeasible s t x) (S : Finset V)
    (h : ∀ i j, 0 < x (i,j) → j ∈ S → i ∈ S) : incoming x S = 0 := by
  refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => ?_
  exact le_antisymm (le_of_not_gt fun he => (mem_sdiff.mp hi).2 (h i j he hj)) (hx.nonneg _)

private theorem before (hx : PathFeasible s t x) (v : V) :
    Reaches x s v ∧ (Reaches x t v → ∀ u, Reaches x u v) := by
  classical
  let A := univ.filter fun i => Reaches x i v
  have mem (i : V) : i ∈ A ↔ Reaches x i v := by simp [A]
  by_cases h : A = univ
  · have all (i : V) : Reaches x i v := (mem i).mp (h.symm ▸ mem_univ i)
    exact ⟨all s,fun _ => all⟩
  have hz : incoming x A = 0 :=
    no_entry hx A fun i j he hj =>
      (mem i).mpr (Relation.ReflTransGen.head he ((mem j).mp hj))
  have hcut := (pathFeasible_iff_closePath hx.distinct hx.nonneg).mp hx
  have hc := hcut.cut A ⟨v,(mem v).mpr .refl⟩ h
  rw [incoming_closePath,hz,zero_add] at hc
  by_cases hs : s ∈ A ∧ t ∉ A
  · exact ⟨(mem s).mp hs.1,fun ht => (hs.2 ((mem t).mpr ht)).elim⟩
  · rw [ite_eq_right hs] at hc; exact (zero_lt_one.not_ge hc).elim

theorem from_source (hx : PathFeasible s t x) (v : V) : Reaches x s v :=
  (before hx v).1

theorem to_sink (hx : PathFeasible s t x) (v : V) : Reaches x v t :=
  (before hx t).2 .refl v

theorem older_mass (hx : PathFeasible s t x) (v : V) :
    outgoing x (older x v) = if s ∈ component x v then 0 else 1 := by
  have ht : t ∉ older x v := fun h => (mem_older.mp h).2 (to_sink hx v)
  have he : incoming x (older x v) = 0 :=
    no_entry hx _ (fun _ _ => older_closed)
  have h := cut_div hx (older x v)
  rw [he,sub_zero,ite_eq_right ht,sub_zero] at h
  by_cases hs : s ∈ component x v
  · simpa only [component_ne_older hs,hs,ite_true,ite_false] using h
  · have hp : s ∈ older x v :=
      mem_older.mpr ⟨from_source hx v,fun h => hs (mem_component.mpr ⟨from_source hx v,h⟩)⟩
    simpa only [hp,hs,ite_true,ite_false] using h

private theorem component_le (hx : PathFeasible s t x) (v : V) (e : V × V) :
    x e * enters (component x v) e ≤ x e * enters (univ \ older x v) e := by
  rcases (hx.nonneg e).eq_or_lt with hz|hp
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hp.le
  by_cases h : e.2 ∈ component x v ∧ e.1 ∉ component x v
  · have ho := enter_older hp h.1 h.2
    simp [enters,h.1,h.2,ho,component_ne_older h.1]
  · unfold enters
    rw [ite_eq_right h]
    split <;> simp

/-- Each component receives one unit with the entering terminal incidence
included, even if the whole graph is a single component. -/
theorem entry_mass (hx : PathFeasible s t x) (v : V) :
    incoming x (component x v) + (if s ∈ component x v then 1 else 0) = 1 := by
  have h : incoming x (component x v) ≤ outgoing x (older x v) := by
    conv => rhs; rw [← Finset.sdiff_sdiff_eq_self (subset_univ (older x v)),outgoing_compl]
    rw [← incoming_eq,← incoming_eq]
    exact sum_le_sum fun e _ => component_le hx v e
  rw [older_mass hx] at h
  by_cases hs : s ∈ component x v
  · rw [ite_eq_left hs] at h ⊢
    have hz : 0 ≤ incoming x (component x v) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => hx.nonneg _
    linarith
  · rw [ite_eq_right hs] at h ⊢
    have hcut := (pathFeasible_iff_closePath hx.distinct hx.nonneg).mp hx
    have hc := hcut.cut _ ⟨v,self_component x v⟩ (fun e => hs (e.symm ▸ mem_univ s))
    rw [incoming_closePath,ite_eq_right (fun k => hs k.1)] at hc
    linarith

theorem exit_mass (hx : PathFeasible s t x) (v : V) :
    outgoing x (component x v) + (if t ∈ component x v then 1 else 0) = 1 := by
  linarith [cut_div hx (component x v), entry_mass hx v]

/-- Every positive arc leaving the strict predecessors enters the component. -/
theorem no_skip (hx : PathFeasible s t x) (he : 0 < x (u,w))
    (hu : u ∈ older x v) (hw : w ∉ older x v) : w ∈ component x v := by
  have eq : ∑ e, x e * enters (component x v) e = ∑ e, x e * enters (univ \ older x v) e := by
    rw [incoming_eq,incoming_eq,← outgoing_compl x (univ \ older x v),Finset.sdiff_sdiff_eq_self (subset_univ _),
      older_mass hx]
    have h := entry_mass hx v
    by_cases hs : s ∈ component x v <;> simp [hs] at h ⊢ <;> linarith
  have term := (sum_eq_sum_iff_of_le (fun e _ => component_le hx v e)).mp eq (u,w) (mem_univ _)
  by_contra hn
  simp [enters,hu,hw,hn] at term
  exact he.ne term

/-- The support components are linearly ordered by reachability. -/
theorem ordered (hx : PathFeasible s t x) (u v : V) : Reaches x u v ∨ Reaches x v u := by
  have hr := from_source hx u
  induction hr with
  | refl => exact Or.inl (from_source hx v)
  | @tail k j _ he ih =>
    by_cases h : Reaches x v k
    · exact Or.inr (h.tail he)
    have hk := mem_older.mpr ⟨ih.resolve_right h,h⟩
    by_cases hj : j ∈ older x v
    · exact Or.inl (mem_older.mp hj).1
    exact Or.inr (mem_component.mp (no_skip hx he hk hj)).2

end ATSP.Path
