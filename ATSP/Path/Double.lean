/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Coloring
public import ATSP.Path.Improvement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unconditional scale-two path guarantee

All ordinary regional gates and the component-return graph are constructed
here. Their fractional bill gives Proposition 5 after a single rounding.
The sharper bound reduces to the scaled regional construction alone.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion Cslib.Algorithms.Lean.TSP

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}

theorem priced_double (P : ReturnPlan hx R) (hr : Representatives x R)
    (H : System (terminals s t) (arcCost c) x Y π) :
    Priced P Y 2 (4 * unpaidTotal P Y) := by
  obtain ⟨D⟩ := setup_exists hr P H
  obtain ⟨B,hb⟩ := direction_exists D
  exact ⟨_,_,inferInstance,inferInstance,B.graph,B.outside hr H,
    B.price_graph.trans_le (add_le_add_right hb _)⟩

theorem fractional_double (c : DirectedMetric V) (s t : V) :
    Fractional c s t 2 4 := by
  intro x Y π R L hx C d T P H _ hr hd
  obtain ⟨U,E,_,_,G,hg,hc⟩ := priced_double P hr H
  rw [split_budget]
  exact close C P T d hr hd H.nonneg le_rfl hg hc

/-- Proposition 5 with no network or other instance-dependent assumptions. -/
theorem scale_two_path (c : DirectedMetric V) (hst : s ≠ t) :
    ∃ ys, Hamiltonian s t ys ∧ ∀ u, PathFeasible s t u →
      walkCost c.cost s ys t ≤ 9.25 * price c.cost u := by
  obtain ⟨x,hx,opt,Y,π,L,H,_,_,pair,_⟩ := two_paths c hst
  obtain ⟨R,hr⟩ := representatives x
  obtain ⟨C⟩ := chain_exists hr hx
  obtain ⟨d,hd⟩ := internal_metrics x H.nonneg
  obtain ⟨T⟩ := table_exists H
  obtain ⟨_,m,_,hs⟩ := savings T hr hx H hd pair (show (1:ℚ) ≤ 3 by norm_num)
  let P := ReturnPlan.ordinary hx R m
  have he : 2 * max (3 * ∑ v ∈ R, T.diameter v) (3 * metPrice Y L - ∑ v ∈ R, T.diameter v) -
      2 * ((∑ A, Y A) - (π t - π s)) ≤ 4 * P.saving C Y d 3 := by
    unfold P
    rw [path_value H,ReturnPlan.ordinary_saving]
    linarith only [hs]
  obtain ⟨ys,hy,hcost⟩ := PathRounding.apply (Fractional.round (fractional_double c s t)) C d T P H pair hr hd
  have bound : walkCost c.cost s ys t ≤ 37/4 * ((∑ A, Y A) - (π t - π s)) := by
    refine scale_two_estimate ?_ he (pair.lower H) (pair.covered H.nonneg)
    rw [show (4:ℚ) - 1 = 3 by norm_num] at hcost
    linarith only [hcost]
  rw [path_value H] at bound
  exact ⟨ys,hy,fun u hu => by linarith only [bound,opt u hu]⟩

def Scaled (c : DirectedMetric V) (s t : V) : Prop :=
  ∀ {x : Amount V} {Y : Shore {s,t} → ℚ} {π : V → ℚ} {R : Finset V}
    {L : Fin 2 → List V} (hx : PathFeasible s t x) (P : ReturnPlan hx R),
    System (terminals s t) (arcCost c) x Y π → Pair x Y L →
    Representatives x R →
    ∃ (n : ℕ) (w σ b : Fin n → ℚ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, 2 ≤ σ i) ∧
      (∀ i, Priced P Y (σ i) (b i)) ∧
      (∑ i, w i * σ i ≤ 2.00391259) ∧ ∑ i, w i * b i ≤ 3.807 * unpaidTotal P Y

theorem Scaled.fractional (h : Scaled c s t) : Fractional c s t 2.00391259 3.807 := by
  intro x Y π R L hx C d T P H pair hr hd
  obtain ⟨n,w,σ,b,hw,unit,hs,hp,hm,hb⟩ := h hx P H pair hr
  refine mixture C T d P hr hd H.nonneg w σ b hw unit hs hp hm hb ?_
  intro v
  let i : component x v := ⟨v,self_component x v⟩
  obtain ⟨l,_,hl⟩ := T.optional hd H.nonneg v i i
  exact (charge_nonneg (toll_nonneg H.nonneg) _ l).trans hl

theorem path_of_scaled (c : DirectedMetric V) (hst : s ≠ t) (h : Scaled c s t) :
    ∃ ys, Hamiltonian s t ys ∧ Ratio c s t ys :=
  path_of_networks c hst h.fractional (fractional_double c s t)

theorem improve_of_scaled (c : DirectedMetric V) (hst : s ≠ t) (h : Scaled c s t)
    {ε : ℚ} (he : 0 < ε) {step : List V → List V}
    (hi : Reduction.Improves c s t 5.664071 (tolerance ε) step) :
    ∃ a, Hamiltonian s t a ∧ Ratio c s t a ∧ ∀ z, Hamiltonian s t z →
      walkCost c.cost s a t ≤ (5.664071 + ε) * walkCost c.cost s z t :=
  both_guarantees c hst h.fractional (fractional_double c s t) he hi

end ATSP.Path.Rooted
