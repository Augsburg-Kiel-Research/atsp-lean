/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Blocks
public import ATSP.Path.Tolls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Diameter walks in a deletion block

Measure actual distances using shortest internal support walks. The middle
walk is a separate interval route for a diameter pair. Already collected
prices contribute zero to every internal arc. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Path Network Cover.Marks
variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}

def residual (Y : Prices.Shore B → ℚ) (S : Finset V) (R : Prices.Shore B) : ℚ :=
  if Disjoint R.val S then Y R else 0

def paid (Y : Prices.Shore B → ℚ) (S : Finset V) := covered Subtype.val Y S

omit [Fintype V] in
theorem residual_nonneg (h : ∀ R, 0 ≤ Y R) (S : Finset V) (R : Prices.Shore B) :
    0 ≤ residual Y S R := by
  unfold residual
  split
  · exact h _
  · exact le_rfl

omit [Fintype V] in
theorem residual_pos {R : Prices.Shore B} :
    0 < residual Y S R ↔ 0 < Y R ∧ Disjoint R.val S := by
  by_cases hd : Disjoint R.val S <;> simp [residual,hd]

theorem paid_univ (Y : Prices.Shore B → ℚ) : paid Y univ = ∑ R, Y R := by
  refine sum_congr rfl fun R _ => ?_
  have hd : ¬Disjoint R.val univ := by
    obtain ⟨i,hi⟩ := R.property.1
    exact not_disjoint_iff.mpr ⟨i,hi,mem_univ i⟩
  exact ite_eq_right hd

theorem paid_step (Y : Prices.Shore B → ℚ) (S : Finset V) (i : V) (l : List V) :
    paid Y (S ∪ (i :: l).toFinset) = paid Y S + coverage (residual Y S) i l := by
  unfold paid covered coverage
  rw [← sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  by_cases hd : Disjoint R.val S <;>
    simp [met,hit,residual,hd,disjoint_comm (a := l.toFinset)]

theorem Cell.edge (ht : Cell x Y S T) (hy : ∀ R, 0 ≤ Y R) {i j : V} (hi : i ∈ T)
    (hj : j ∈ T) : Path.toll Y i j = Path.toll (residual Y S) i j := by
  refine sum_congr rfl fun R _ => ?_
  by_cases hd : Disjoint R.val S
  · simp [residual,hd]
  rcases (hy R).eq_or_lt with hz | hp
  · simp [residual,← hz]
  have e : i ∈ R.val ↔ j ∈ R.val :=
    ⟨ht.uniform R hp hd _ hi _ hj, ht.uniform R hp hd _ hj _ hi⟩
  simp [Prices.enters,e,residual,hd]

theorem Cell.walk (ht : Cell x Y S T) (hy : ∀ R, 0 ≤ Y R)
    {i j : V} {l : List V} (hl : Route x T i j l) :
    charge (Path.toll Y) i l = charge (Path.toll (residual Y S)) i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [charge,charge,ht.edge hy hl.start hl.tail.start,ih hl.tail]

theorem interval (ht : Block x Y S T) (h : Prices.System 0 (Prices.arcCost c) x Y π)
    {i j : V} (hi : i ∈ T) (hj : j ∈ T) :
    ∃ l, Route x T i j l ∧ (i :: l).Nodup ∧
      (∀ R, 0 < residual Y S R → Once R.val i l) ∧
      charge (Path.toll Y) i l ≤ coverage (residual Y S) i l := by
  obtain ⟨a,ha⟩ := route_of_reach hi (ht.strong _ hi _ hj)
  let A := univ.filter (fun R => 0 < residual Y S R)
  have pos (R) (hr : R ∈ A) := residual_pos.mp (mem_filter.mp hr).2
  have allow (R) (hr : R ∈ A) : Disjoint T R.val ∨ R.val ⊆ T :=
    or_iff_not_imp_left.mpr (ht.whole h (pos _ hr).1 (pos _ hr).2)
  obtain ⟨l,hl,nd,ho⟩ := normalize A Subtype.val
    (fun R hr Q hq => h.laminar R Q (pos R hr).1 (pos Q hq).1)
    (fun R hr => h.strong R (pos R hr).1) allow ha
  have once (R) (hr : 0 < residual Y S R) := ho R (mem_filter.mpr ⟨mem_univ _,hr⟩)
  refine ⟨l,hl,nd,once,?_⟩
  have hp (v : V) : 0 ≤ halfPrice (residual Y S) v := by
    apply sum_nonneg
    intro R _
    split
    · exact div_nonneg (residual_nonneg h.nonneg _ R) (by decide)
    · exact le_rfl
  rw [ht.toCell.walk h.nonneg hl,coverage_eq _ hl.walk once (residual_nonneg h.nonneg S)]
  exact (le_add_of_nonneg_right (hp i)).trans (le_add_of_nonneg_right (hp j))

/-- The two claims about a diameter. Witnesses include the actual arms. -/
structure Diameter (x : Amount V) (Y : Prices.Shore B → ℚ) (T : Finset V)
    (i j : V) (L : ℚ) : Prop where
  bounded : ∀ u ∈ T, ∀ v ∈ T, ∃ l, Route x T u v l ∧ charge (Path.toll Y) u l ≤ L
  attained : ∀ l, Route x T i j l → L ≤ charge (Path.toll Y) i l

theorem diameter (ht : Block x Y S T) (hy : ∀ R, 0 ≤ Y R) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ L, Diameter x Y T i j L := by
  classical
  obtain ⟨D,hD,grid⟩ := common_grid (toll_nonneg hy)
  have opt (e : T × T) : ∃ l, Route x T e.1 e.2 l ∧
      ∀ m, Route x T e.1 e.2 m →
        charge (Path.toll Y) e.1 l ≤ charge (Path.toll Y) e.1 m := by
    let P (k : ℕ) := ∃ l, Route x T e.1 e.2 l ∧ D * charge (Path.toll Y) e.1 l = k
    have hp : ∃ k, P k := by
      obtain ⟨l,hl⟩ := route_of_reach e.1.property (ht.strong _ e.1.property _ e.2.property)
      obtain ⟨k,hk⟩ := grid e.1 l
      exact ⟨k,l,hl,hk⟩
    obtain ⟨l,hl,hk⟩ := Nat.find_spec hp
    refine ⟨l,hl,fun m hm => ?_⟩
    obtain ⟨r,hr⟩ := grid e.1 m
    apply (mul_le_mul_iff_right₀ hD).mp
    rw [hk,hr]
    exact Nat.cast_le.mpr (Nat.find_min' hp (m := r) ⟨m,hm,hr⟩)
  choose route good best using opt
  obtain ⟨a,ha⟩ := ht.inhabited
  let e : T × T := (⟨a,ha⟩,⟨a,ha⟩)
  obtain ⟨p,_,hm⟩ := exists_max_image univ
    (fun q : T × T => charge (Path.toll Y) q.1 (route q)) ⟨e,mem_univ _⟩
  refine ⟨_,p.1.property,_,p.2.property,_,?_,best p⟩
  intro i hi j hj
  let q : T × T := (⟨i,hi⟩,⟨j,hj⟩)
  exact ⟨_,good q,hm q (mem_univ _)⟩

end ATSP.Deletion
