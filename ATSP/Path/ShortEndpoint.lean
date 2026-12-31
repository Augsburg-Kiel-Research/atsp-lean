/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Density
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exact common endpoint for the path scale law -/

@[expose] public section
noncomputable section
namespace ATSP.Path.Short.ShortLaw
open Finset ATSP.Scale

variable {T : Finset ℚ} {ι : Type*} (D : ShortLaw (cuts T))

theorem descendant {A : ℝ} (f : Charge)
    (initial : f 2 false + f 2 true ≤ 6*A)
    (other : ∀ s, 2 ≤ s → s < 3 → f s false + f s true ≤ 8*A) :
    expectation D.law f ≤ 306/100 * A := by
  have hh := D.dist.inside.widen le_rfl limit_lt.le
  have upper : avg D.tail (fun s => (f s false + f s true)/2) ≤ 4*A * (3/50) := by
    rw [← D.residual, ← avg_const]
    apply hh.avg_mono
    intro s hs ht
    linarith only [other s hs ht]
  rw [expectation,law,avg_cons]
  change 47/50 * ((f 2 false + f 2 true)/2) + _ ≤ _
  linarith only [upper,initial]

theorem special {d e Φ Ψ A W : ℝ} (hd : 0 ≤ d) (hde : d ≤ e) (he : 0 < e)
    (hr : 1/e ∈ cuts T) (hn : 0 ≤ Ψ)
    (f : Charge) (cost : ∀ s, 2 ≤ s → s < 3 →
      f s false + f s true ≤ 2*(W + if s*e < 1 then s*d*Φ - Ψ else 0))
    (ok : W + (47/50*d/e)*max 0 (Φ-Ψ) ≤ 3807/1000*A) :
    expectation D.law f ≤ 3807/1000*A := by
  have h : expectation D.law f ≤
      avg D.law (fun s => W + if s*e < 1 then s*d*Φ - Ψ else 0) := by
    apply D.inside.avg_mono
    intro s hs ht
    linarith only [cost s hs ht]
  rw [avg_add,avg_const,D.total,mul_one] at h
  exact h.trans ((add_le_add_right (D.scale_term hd hde he hr hn) _).trans ok)

theorem expectation_mono {f g : Charge}
    (h : ∀ s, 2 ≤ s → s < 3 → ∀ o, f s o ≤ g s o) :
    expectation D.law f ≤ expectation D.law g := by
  apply D.inside.avg_mono
  intro s hs ht
  linarith only [h s hs ht false,h s hs ht true]

/-- At least one tested endpoint and orientation meets the global mean. -/
theorem exists_test (f : Lines) :
    ∃ p ∈ tests T, ∃ o, trial f T p o ≤ expectation D.law (value f T) := by
  obtain ⟨p,hp,h⟩ := D.inside.exists_le D.total
    (fun s => (value f T s false + value f T s true)/2)
  change (value f T p.1 false + value f T p.1 true)/2 ≤ expectation D.law (value f T) at h
  obtain ⟨lo,hi,_⟩ := D.inside.range p hp
  rcases le_total (value f T p.1 false) (value f T p.1 true) with le | le
  · obtain ⟨q,hq,hc⟩ := endpoint T f p.1 false lo hi
    exact ⟨q,hq,false,by linarith only [hc,h,le]⟩
  · obtain ⟨q,hq,hc⟩ := endpoint T f p.1 true lo hi
    exact ⟨q,hq,true,by linarith only [hc,h,le]⟩

/-- All gate bounds are first summed, even when the gates are dependent. -/
theorem sum_charges (S : Finset ι) (gate : ι → Charge) (A : ι → ℝ) (P β : ℝ)
    (f : Lines) (hp : 0 ≤ P)
    (bounds : ∀ i ∈ S, expectation D.law (gate i) ≤ β * A i)
    (upper : ∀ s, 2 ≤ s → s < 3 → ∀ o, value f T s o ≤ s*P + ∑ i ∈ S, gate i s o) :
    expectation D.law (value f T) ≤ 200391259/100000000 * P + β * ∑ i ∈ S, A i := by
  have h := D.expectation_mono (f := value f T)
    (g := fun s o => s*P + ∑ i ∈ S, gate i s o) upper
  refine h.trans ?_
  rw [expectation_add D.law (fun s _ => s*P) (fun s o => ∑ i ∈ S, gate i s o),
    expectation_physical,expectation_sum,mul_comm P,mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right D.mean.le hp) (sum_le_sum bounds)

end ATSP.Path.Short.ShortLaw
