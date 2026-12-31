/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.ReturnRule
public import ATSP.Runtime.OptimizeBatch
public import ATSP.Path.SelectPath
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! # The short path prices and the common rational endpoint

The integral of the short scale law is used only to prove the existence
of a successful endpoint. The actual search uses the affine prices.
-/

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path ATSP.Local Prices Deletion Rank ATSP.Certificate.Tour

variable {V : Type} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {vs : List V} {A : Finset (Finset V)} {edge : V → V → ℚ}
    {n : ℕ} {f : Fin n → Node x Y}

def specialRates (A : Finset (Finset V)) (d : Short.Action x φ Y S T) : Lines :=
  let M := d.m.model
  let i := M.value d.x₀ d.y₀ d.H.start
  let j := M.value d.x₀ d.y₀ d.H.stop
  let z := Decision.point M d.x₀ d.y₀
  let w := fare (A := Decision.relevant A S T) (fun R => rawPrice Y S R.val / d.L)
    d.H.start d.H.trail
  quoted d.L w (incoming φ T) (outgoing φ T) i.a j.b (Table.armAt i j d.r) (i.k+j.g)
    (Table.xAt z i j d.k) (Table.yAt i j d.k) (Table.zAt i j d.k)

theorem specialRates_eq (ha : Reach.Active A Y) (d : Short.Action x φ Y S T) :
    specialRates A d = d.lines := by
  unfold specialRates GenericDecision.lines
  dsimp only
  rw [Decision.relevant_eq ha,Decision.charge_eq]
  rfl

variable (F : Control f S)

def shortRates (vs : List V) (A : Finset (Finset V)) (edge : V → V → ℚ)
    (i : Fin n) (e : Saved (f i) (F.lower i) (Clear F i)) : Lines :=
  match e with
  | .regular .. => ordinaryRates vs edge F i
  | .forward _ d .. => specialRates A d
  | .backward _ d .. => Local.flip (specialRates A d)

theorem shortRates_spec (full : ∀ i, i ∈ vs) (ha : Reach.Active A Y)
    (he : edge = toll Y) (h : System 0 (arcCost c) x Y π)
    (stable : Stable F) (D : Short.ShortLaw (Scale.cuts (thresholds F)))
    (i : Fin n) (e : Saved (f i) (F.lower i) (Clear F i)) :
    let g := shortRates F vs A edge i e
    GenericPriced F i g ∧ Scale.expectation D.law (Scale.value (lift g) (thresholds F)) ≤
      3807/1000 * (f i).A := by
  cases e with
  | regular ho =>
    have hd := radius_spec full he h.nonneg ho.1
    simp only [shortRates,ordinaryRates_eq vs he]
    exact ⟨.regular _ hd,Short.usual_mean F i D h stable hd ho⟩
  | forward hc a hi hj hl =>
    simp only [shortRates,specialRates_eq ha]
    refine ⟨.forward hc a.toGenericDecision hi hj hl,?_⟩
    rw [Node.A,hi,hl]
    exact a.cost_bound D (cut F i false) (f i).block h
  | backward hc a hi hj hl =>
    simp only [shortRates,specialRates_eq ha]
    refine ⟨.backward hc a.toGenericDecision hi hj hl,?_⟩
    rw [flip_mean]
    have eq : (f i).A = coverage (Deletion.residual Y (f i).prior) a.H.start a.H.trail := by
      simp only [Node.A,coverage,hit,hl,List.toFinset_reverse]
    rw [eq]
    exact a.cost_bound D (cut F i true) (reverse_block (f i).block) (reverse_system h F.feasible)

theorem short_rates (full : ∀ i, i ∈ vs) (ha : Reach.Active A Y)
    (he : edge = toll Y) (h : System 0 (arcCost c) x Y π)
    (stable : Stable F) (e : ∀ i, Saved (f i) (F.lower i) (Clear F i))
    {P : ℚ} (hP : 0 ≤ P) :
    let g := fun i => shortRates F vs A edge i (e i)
    (∀ i, GenericPriced F i (g i)) ∧ ∃ q ∈ Scale.tests (thresholds F), ∃ o,
      q.1*P + ∑ i, evaluate (g i) (thresholds F) q o ≤
      2.00391259 * P + 3.807 * ((∑ R, Y R) - paid Y S) := by
  let g := fun i => shortRates F vs A edge i (e i)
  obtain ⟨D⟩ := Short.exists_law (Scale.cuts (thresholds F))
  have ok := fun i => shortRates_spec F full ha he h stable D i (e i)
  have bound := D.sum_charges univ (fun i => Scale.value (lift (g i)) (thresholds F))
    (fun i => ((f i).A:ℝ)) P (3807/1000) (lift (total P g)) (by exact_mod_cast hP)
    (fun i _ => (ok i).2) (fun σ _ _ o => (total_value P g (thresholds F) σ o).le)
  rw [← Rat.cast_sum,F.schedule.identity] at bound
  obtain ⟨q,hq,o,le⟩ := D.exists_test (lift (total P g))
  refine ⟨fun i => (ok i).1,q,hq,o,?_⟩
  rw [show (2.00391259:ℚ) = 200391259/100000000 by norm_num,
    show (3.807:ℚ) = 3807/1000 by norm_num,← total_cost,← Rat.cast_le (K := ℝ),evaluate_cast]
  simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using le.trans bound

end ATSP.Runtime.Return
