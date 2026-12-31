/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Observe
public import ATSP.Path.Double
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The affine objective for choosing one common endpoint

The path reduction uses the local bound for an arbitrary nonnegative
coefficient of the scale. This lets the endpoint search include the
physical bill and all optional returns before choosing an orientation.
-/

set_option synthInstance.maxSize 1024

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network Deletion ATSP.Scaled Attachment

/-- Cost and structural properties required of the selected ledger. -/
def Selected {U : Type*} [DecidableEq U] [Fintype U] {A : Finset U}
    (m : Amount U) (w : Shore A → ℚ) (S : Finset U) (σ b : ℚ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → Node m w) (F : Control f S) (τ : ℚ)
    (D : Ledger m (fun i => (f i).zone) σ τ) (a : Fin n → Tariff U),
    (∀ i, (a i).Covers (D.p i) (f i)) ∧
    (∀ M, Observation F D M → Uniform M S → Uniform M univ) ∧
    ∑ i, (a i).total (D.p i) σ ≤ b

def Select (U : Type*) [DecidableEq U] [Fintype U] (μ B : ℚ) : Prop :=
  ∀ {A S : Finset U} {m : Amount U} {w : Shore A → ℚ} {q : U → ℚ} {c : DirectedMetric U},
    System 0 (arcCost c) m w q → TourFeasible m → S.Nonempty →
    ∀ K : ℚ, 0 ≤ K → ∃ σ b : ℚ, 2 ≤ σ ∧
    (Selected m w S σ b ∨ Selected (Rank.rev m) w S σ b) ∧
    σ * K + b ≤ μ * K + B * ((∑ i, w i) - paid w S)

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable {P : ReturnPlan hx R} {π : V → ℚ} {c : DirectedMetric V}
variable {σ b μ B : ℚ}

theorem selected_priced (hr : Representatives x R) (hn : ∀ A, 0 ≤ Y A) (o : Bool)
    (h : Selected (directed o hx) (prices x R Y) (seed P) σ b) :
    Priced P Y σ b := by
  obtain ⟨n,f,F,τ,D,a,hc,hu,hb⟩ := h
  have he (i : Fin n) : ∃ v : R, F.W i ⊆ embed (component x v.val) := by
    obtain ⟨u,hu⟩ := (f i).block.inhabited
    cases u with
    | none => exact (disjoint_left.mp (f i).block.disjoint hu
        (F.schedule.subset i (mem_insert_self _ _))).elim
    | some u =>
      obtain ⟨v,hv,hu'⟩ := hr.all u
      let g : R := ⟨v,hv⟩
      refine ⟨g,(F.owner i).2.2 _ (retained_mono _ (F.schedule.subset i)
        (marker_retained P hn g)) ?_⟩
      refine fun j hj => (f i).block.uniform _ (marker_positive hn x g) ?_ _ hu _ hj
        (some_mem.mpr hu')
      exact fun hd => seed_marks P g (Disjoint.mono_right (F.schedule.subset i) hd)
  choose v hv using he
  let L : Adjusted P Y σ τ := ⟨o,n,f,F,v,hv,D,a,hc⟩
  exact ⟨_,_,inferInstance,inferInstance,L.graph,Adjusted.outside hr (B := L) hu,
    L.price_graph.trans_le (add_le_add_right hb _)⟩

def slope (T : Table x Y) (R : Finset V) :=
  price (toll Y) x + ∑ v : R, T.diameter v.val

theorem slope_nn (hx : PathFeasible s t x) (T : Table x Y) {d : Metrics x}
    (hd : Internal Y d) (hy : ∀ A, 0 ≤ Y A) : 0 ≤ slope T R := by
  refine add_nonneg (sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (toll_nonneg hy i j) (hx.nonneg (i,j))) ?_
  refine sum_nonneg fun v _ => ?_
  let i : component x v.val := ⟨v.val,self_component x v.val⟩
  obtain ⟨l,_,hl⟩ := T.optional hd hy v.val i i
  exact (charge_nonneg (toll_nonneg hy) _ l).trans hl

theorem affine_comparison (C : Chain hx R) (T : Table x Y) (d : Metrics x)
    (P : ReturnPlan hx R) (h : σ * slope T R + b ≤ μ * slope T R + B * unpaidTotal P Y) :
    σ * price (toll Y) x + returns C T d P σ + b ≤ gateBudget C T d P μ B := by
  rw [split_budget]
  simp only [slope] at h
  simp only [returns,sum_add_distrib,← mul_sum]
  linarith only [h]

theorem Select.fractional (h : Select (Option V) μ B) :
    Fractional c s t μ B := by
  intro x Y π R L hx C d T P H _ hr hd
  obtain ⟨σ,b,hl,hp,hb⟩ := h (system hx H R) (subdivide_feasible hx)
    (seed_nonempty P) _ (slope_nn (R := R) hx T hd H.nonneg)
  have he : Priced P Y σ b := hp.elim
    (fun h => selected_priced hr H.nonneg false h)
    (fun h => selected_priced hr H.nonneg true h)
  obtain ⟨U,E,_,_,G,hg,hc⟩ := he
  obtain ⟨A,hA⟩ := close C P T d hr hd H.nonneg hl hg hc
  rw [unpaid_eq hr P H] at hb
  exact ⟨A,hA.trans (affine_comparison C T d P hb)⟩

theorem path_of_select (c : DirectedMetric V) (hst : s ≠ t)
    (h : Select (Option V) 2.00391259 3.807) :
    ∃ ys, Hamiltonian s t ys ∧ Ratio c s t ys :=
  path_of_networks c hst h.fractional (fractional_double c s t)

end ATSP.Path.Rooted
