/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Splice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Application of the gate budget to open regional graphs

The same implication works for a single scale or a finite mixture.
It separates the component returns from the regional construction.
-/

@[expose] public section
noncomputable section
namespace ATSP.Path.Rooted
open Finset Prices Network

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
variable {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
variable (C : Chain hx R) (P : ReturnPlan hx R) (T : Table x Y) (d : Metrics x) {σ : ℚ}

open scoped Classical

def insideBill (x : Amount V) (Y : Shore {s,t} → ℚ) (σ : ℚ) :=
  σ * (price (toll Y) x - ∑ e, weighted x s t (tollAt Y) e)

theorem insideBill_eq (x : Amount V) (Y : Shore {s,t} → ℚ) (σ : ℚ) :
    insideBill x Y σ = σ * ∑ e, subdivide s t x e * (if outer x e then 0 else tollAt Y e) := by
  rw [insideBill,← tollAt_sum s t,← sum_sub_distrib]
  refine congrArg (σ * ·) (sum_congr rfl fun e _ => ?_)
  unfold weighted
  split <;> simp

variable {U E : Type u} [Fintype U] [Fintype E] {G : RegionGraph U E hx σ}

theorem close (hr : Representatives x R) (hd : Internal Y d)
    (hy : ∀ A, 0 ≤ Y A) (hl : 2 ≤ σ) (good : G.Outside P Y) {b : ℚ}
    (hc : ∑ i, G.cost i * G.mass i ≤ insideBill x Y σ + b) :
    ∃ A : Program x Y (fun v => (P.middle v).visits),
      A.network.bill A.network.mass ≤ σ * price (toll Y) x + returns C T d P σ + b := by
  let A : Program x Y (fun v => (P.middle v).visits) :=
    ⟨_,_,G.splice C P T d hr hl,fun _ h => RegionGraph.decoder good hd hy h⟩
  refine ⟨A,?_⟩
  rw [Circuit.bill,Fintype.sum_sum_type]
  change (∑ i, G.cost i * G.mass i) + (∑ e, receipt C P T d e * amount C P σ e) ≤ _
  rw [insideBill] at hc
  linarith only [hc,return_bill C P T d hr hy hl]

def Priced (P : ReturnPlan hx R) (Y : Shore {s,t} → ℚ) (σ b : ℚ) :=
  ∃ (U E : Type u) (_ : Fintype U) (_ : Fintype E) (G : RegionGraph U E hx σ),
    G.Outside P Y ∧ ∑ i, G.cost i * G.mass i ≤ insideBill x Y σ + b

variable {C T d P}

theorem mixture (C : Chain hx R) (T : Table x Y) (d : Metrics x) (P : ReturnPlan hx R)
    (hr : Representatives x R) (hd : Internal Y d) (hy : ∀ A, 0 ≤ Y A)
    {I : Type*} [Fintype I] (w σ b : I → ℚ) {μ B : ℚ}
    (hw : ∀ i, 0 ≤ w i) (unit : ∑ i, w i = 1) (hs : ∀ i, 2 ≤ σ i)
    (plans : ∀ i, Priced P Y (σ i) (b i))
    (mean : ∑ i, w i * σ i ≤ μ)
    (budget : ∑ i, w i * b i ≤ B * unpaidTotal P Y)
    (nonneg : ∀ i, 0 ≤ T.diameter i) :
    ∃ A : Program x Y (fun v => (P.middle v).visits),
      A.network.bill A.network.mass ≤ gateBudget C T d P μ B := by
  let f (i) := σ i * price (toll Y) x + returns C T d P (σ i) + b i
  have hp := sum_nonneg (s := (univ : Finset V)) fun i _ =>
    sum_nonneg (s := (univ : Finset V)) fun j _ =>
      mul_nonneg (toll_nonneg hy i j) (hx.nonneg (i,j))
  have hm := mul_le_mul_of_nonneg_right mean (show 0 ≤ price (toll Y) x from hp)
  have hg (v : R) : (∑ i, w i * ((P.middle v).tolls Y + payment C d P.middle P.y v +
      (σ i - 2) * T.diameter v.val)) ≤
      (P.middle v).tolls Y + payment C d P.middle P.y v + (μ - 2) * T.diameter v.val := by
    simp only [mul_add,← mul_assoc,mul_sub,sum_add_distrib,← sum_mul,sum_sub_distrib,unit,one_mul]
    linarith only [mul_le_mul_of_nonneg_right mean (nonneg v.val)]
  have he : ∑ i, w i * returns C T d P (σ i) ≤ returns C T d P μ := by
    simp only [returns,mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun v _ => hg v
  have hf : ∑ i, w i * f i ≤ gateBudget C T d P μ B := by
    simp only [f,mul_add,sum_add_distrib,← mul_assoc,← sum_mul,split_budget]
    exact add_le_add (add_le_add hm he) budget
  obtain ⟨i,_,hw'⟩ := exists_ne_zero_of_sum_ne_zero (unit.trans_ne one_ne_zero)
  have : ∃ i, f i ≤ gateBudget C T d P μ B := by
    by_contra! h
    have low := sum_lt_sum (s := univ)
      (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (h i) ((hw i).lt_of_ne (Ne.symm hw'))⟩
    rw [← sum_mul,unit,one_mul] at low
    exact low.not_ge hf
  obtain ⟨j,hj⟩ := this
  obtain ⟨U,E,_,_,G,hg,hc⟩ := plans j
  obtain ⟨A,hA⟩ := close C P T d hr hd hy (hs j) hg hc
  exact ⟨A,hA.trans hj⟩

end ATSP.Path.Rooted
