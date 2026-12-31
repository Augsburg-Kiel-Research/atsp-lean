/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnSchedule
public import ATSP.Runtime.ReturnMarkers
public import ATSP.Runtime.ReturnOrdinary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The ordinary walk rule with an explicit positive-shore list -/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path Prices Network Deletion Runtime.Paths

variable {V : Type} [DecidableEq V] [Fintype V] {B S D : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {shores : List (Finset V)} {edge : V → V → ℚ} {s t : V}

def simple (vs : List V) (x : Amount V) (shores : List (Finset V)) (S D : Finset V)
    (s t : V) :=
  let A := shores.filter (fun U => decide (Disjoint U S))
  normalize vs x D A s ((shortest vs x D (fun _ _ => 0) s t).getD [])

theorem simple_spec (full : ∀ i, i ∈ vs) (ha : Reach.Active shores.toFinset Y)
    (ht : Block x Y S D) (h : System 0 (arcCost c) x Y π) (hi : s ∈ D) (hj : t ∈ D) :
    let l := simple vs x shores S D s t
    Route x D s t l ∧ (s :: l).Nodup ∧
      (∀ R, 0 < residual Y S R → Once R.val s l) ∧
      charge (toll Y) s l ≤ coverage (residual Y S) s l := by
  let L := vs
  let A := shores.filter (fun U => decide (Disjoint U S))
  have remaining {T} : T ∈ A ↔ ∃ R : Shore B, R.val = T ∧ 0 < residual Y S R := by
    rw [show T ∈ A ↔ T ∈ shores ∧ decide (Disjoint T S) = true from List.mem_filter,
      decide_eq_true_eq,← List.mem_toFinset,ha T]
    constructor
    · rintro ⟨⟨R,rfl,hp⟩,hd⟩
      exact ⟨R,rfl,residual_pos.mpr ⟨hp,hd⟩⟩
    · rintro ⟨R,rfl,hp⟩
      exact ⟨⟨R,rfl,(residual_pos.mp hp).1⟩,(residual_pos.mp hp).2⟩
  have pos (U) (hu : U ∈ A) :
      ∃ R : Shore B, R.val = U ∧ 0 < Y R ∧ Disjoint R.val S := by
    obtain ⟨R,rfl,hr⟩ := remaining.mp hu
    exact ⟨R,rfl,residual_pos.mp hr⟩
  have lam : ∀ U ∈ A, ∀ T ∈ A, Disjoint U T ∨ U ⊆ T ∨ T ⊆ U := by
    intro U hu T ht
    obtain ⟨R,rfl,hr,_⟩ := pos U hu
    obtain ⟨Q,rfl,hq,_⟩ := pos T ht
    exact h.laminar R Q hr hq
  have strong : ∀ U ∈ A, Strong x U := by
    intro U hu
    obtain ⟨R,rfl,hr,_⟩ := pos U hu
    exact h.strong R hr
  have allow : ∀ U ∈ A, Disjoint D U ∨ U ⊆ D ∨ D ⊆ U := by
    intro U hu
    obtain ⟨R,rfl,hr,hd⟩ := pos U hu
    exact or_iff_not_imp_left.mpr fun hn => .inl (ht.whole h hr hd hn)
  obtain ⟨m,he,hm,_⟩ := zero_path full ht.strong hi hj
  simp only [simple,he,Option.getD_some]
  obtain ⟨hl,nd,_,ho⟩ := normalize_spec full lam strong allow hm
  have once (R) (hr : 0 < residual (Y) S R) :=
    ho R.val (remaining.mpr ⟨R,rfl,hr⟩)
  refine ⟨hl,nd,once,?_⟩
  have hp (v : V) : 0 ≤ halfPrice (residual (Y) S) v := by
    apply sum_nonneg
    intro R _
    split
    · exact div_nonneg (residual_nonneg h.nonneg _ R) (by decide)
    · exact le_rfl
  change charge _ _ (normalize L x D A s m) ≤ coverage _ _ (normalize L x D A s m)
  rw [ht.toCell.walk h.nonneg hl,coverage_eq _ hl.walk once (residual_nonneg h.nonneg S)]
  exact (le_add_of_nonneg_right (hp s)).trans (le_add_of_nonneg_right (hp t))

def baseline (vs : List V) (x : Amount V) (edge : V → V → ℚ) (shores : List (Finset V))
    (S D : Finset V) (r : V) : Process.Walk V :=
  match Paths.farthest vs x D edge with
  | none => (r,r,[])
  | some (i,j) => (i,j,simple vs x shores S D i j)

theorem baseline_spec (full : ∀ i, i ∈ vs) (ha : Reach.Active shores.toFinset Y)
    (he : edge = toll Y) (ht : Block x Y S D) (h : System 0 (arcCost c) x Y π) (r : V) :
    let w := baseline vs x edge shores S D r
    ∃ a : Route x D w.1 w.2.1 w.2.2, Node.Ordinary ⟨S,D,ht,w.1,w.2.1,w.2.2,a⟩ := by
  obtain ⟨i,j,eq,hi,hj,hd⟩ := Paths.diameter_spec full h.nonneg ht
  obtain ⟨hr,nd,ho,hw⟩ := simple_spec full ha ht h hi hj
  simp only [baseline,he,eq]
  exact ⟨hr,nd,ho,hw,_,hd⟩

abbrev Baseline (p : Node x Y) (_ : Amount V) (_ : Prop) := PLift p.Ordinary

def ordinaryRule (full : ∀ i, i ∈ vs) (ha : Reach.Active shores.toFinset Y)
    (he : edge = toll Y) (h : System 0 (arcCost c) x Y π) (r : V) :
    Schedule.Rule (Baseline (x := x) (Y := Y)) := by
  intro S T ht _ _ _ _ _ b
  let spec := baseline_spec full ha he ht h r
  exact ⟨baseline vs x edge shores S T r,spec.choose,⟨spec.choose_spec⟩⟩

end ATSP.Runtime.Return
