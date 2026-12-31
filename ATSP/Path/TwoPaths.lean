/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Tolls
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Two price-disjoint interval paths and their bound (Lemma 13) -/

@[expose] public section
namespace ATSP.Path
open Finset Prices

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {x : Amount V}
variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}

structure Pair (x : Amount V) (Y : Shore {s,t} → ℚ) (L : Fin 2 → List V) : Prop where
  walk : ∀ i, SupportWalk x s t (L i)
  simple : ∀ i, (s :: L i).Nodup
  once : ∀ i S, 0 < Y S → Once S.val s (L i)
  disjoint : ∀ S, 0 < Y S →
    Disjoint (s :: L 0).toFinset S.val ∨ Disjoint (s :: L 1).toFinset S.val

theorem interval_path (H : System (terminals s t) (arcCost c) x Y π)
    {D : Finset V} (hr : InSet x D s t) (hne : s ≠ t) (hs : Saturated Y D) :
    ∃ l, Route x D s t l ∧ (s :: l).Nodup ∧ ∀ S, 0 < Y S → Once S.val s l := by
  have start : s ∈ D := by
    rcases Relation.ReflTransGen.cases_head hr with e|⟨_,h,_⟩
    · exact (hne e).elim
    · exact h.1
  obtain ⟨l,hl⟩ := route_of_reach start hr
  let A := univ.filter (fun S => 0 < Y S)
  have mem {S} (h : S ∈ A) := (mem_filter.mp h).2
  obtain ⟨m,hm,nd,ho⟩ := normalize A (fun S => S.val)
    (fun i hi j hj => H.laminar i j (mem hi) (mem hj))
    (fun i hi => H.strong i (mem hi))
    (fun i hi => or_iff_not_imp_left.mpr fun h => hs _ (mem hi) (not_disjoint_iff.mp h)) hl
  exact ⟨_,hm,nd,fun S h => ho S (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem pair_paths (hx : PathFeasible s t x) (H : System (terminals s t) (arcCost c) x Y π)
    (ha : ∀ S, 0 < Y S → Avoids x S.val s t) : ∃ L, Pair x Y L := by
  obtain ⟨D,hr,hs,hd⟩ := two_regions hx H ha
  choose L hl hnd ho using fun i => interval_path H (hr i) hx.distinct (hs i)
  have sub (i : Fin 2) : (s :: L i).toFinset ⊆ D i :=
    fun v hv => (hl i).stays _ (List.mem_toFinset.mp hv)
  exact ⟨L,fun i => (hl i).walk,hnd,ho,fun S hp =>
    (hd S hp).imp (disjoint_of_subset_left (sub 0)) (disjoint_of_subset_left (sub 1))⟩

def metPrice (Y : Shore {s,t} → ℚ) (L : Fin 2 → List V) : ℚ :=
  coverage Y s (L 0) + coverage Y s (L 1)

variable {L : Fin 2 → List V}

theorem Pair.covered (h : Pair x Y L) (hy : ∀ S, 0 ≤ Y S) : metPrice Y L ≤ ∑ S, Y S := by
  rw [metPrice,coverage,coverage,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rcases (hy S).eq_or_lt with hz|hp
  · simp [← hz]
  rw [← mul_add]
  apply mul_le_of_le_one_right hp.le
  rcases h.disjoint S hp with hd|hd
  · rw [show hit S.val s (L 0) = 0 from ite_eq_left hd,zero_add]
    exact hit_le _ _ _
  · rw [show hit S.val s (L 1) = 0 from ite_eq_left hd,add_zero]
    exact hit_le _ _ _

theorem Pair.total_toll (h : Pair x Y L) (hy : ∀ S, 0 ≤ Y S) :
    metPrice Y L = Network.charge (toll Y) s (L 0) + Network.charge (toll Y) s (L 1) := by
  have he (i : Fin 2) : coverage Y s (L i) = Network.charge (toll Y) s (L i) := by
    rw [coverage_eq _ (h.walk i) (h.once i) hy,
      halfPrice_zero _ (show s ∈ ({s,t} : Finset V) by simp),
      halfPrice_zero _ (show t ∈ ({s,t} : Finset V) by simp),add_zero,add_zero]
  rw [metPrice,he,he]

theorem Pair.lower (h : Pair x Y L) (H : System (terminals s t) (arcCost c) x Y π) :
    2 * (π t - π s) ≤ metPrice Y L := by
  have each (i : Fin 2) : π t - π s ≤ Network.charge (toll Y) s (L i) := by
    have hc := walk_cost H (h.walk i)
    rw [potential,potential,halfPrice_zero _ (show s ∈ ({s,t} : Finset V) by simp),
      halfPrice_zero _ (show t ∈ ({s,t} : Finset V) by simp)] at hc
    linarith [charge_nonneg c.nonneg s (L i)]
  rw [h.total_toll H.nonneg]
  linarith [each 0,each 1]

/-- Lemma 13, including both inequalities in (27). -/
theorem two_paths (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ x, PathFeasible s t x ∧ (∀ u, PathFeasible s t u → price c.cost x ≤ price c.cost u) ∧
      ∃ (Y : Shore {s,t} → ℚ) (π : V → ℚ) (L : Fin 2 → List V),
        System (terminals s t) (arcCost c) x Y π ∧
        (∑ S, Y S) - (π t - π s) = price c.cost x ∧
        (∀ i j, 0 < x (i,j) → c.cost i j = toll Y i j + potential Y π j - potential Y π i) ∧
        Pair x Y L ∧ 2 * (π t - π s) ≤ metPrice Y L ∧
        metPrice Y L = Network.charge (toll Y) s (L 0) + Network.charge (toll Y) s (L 1) ∧
        metPrice Y L ≤ ∑ S, Y S := by
  obtain ⟨x,hx,hm,Y,π,H,hp,ha⟩ := avoiding_system c hst
  obtain ⟨L,hL⟩ := pair_paths hx H ha
  exact ⟨_,hx,hm,Y,π,L,H,by linarith,fun _ _ => arc_cost H,hL,hL.lower H,
    hL.total_toll H.nonneg,hL.covered H.nonneg⟩

end ATSP.Path
