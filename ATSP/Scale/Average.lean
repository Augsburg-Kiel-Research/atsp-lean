/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Endpoints
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shared scales, the two orientations and the endpoint bound

The same law and the same orientation are used at every node. The bounds
in this file concern fractional charges before rounding. There is only one
application of the averaging principle, after all charges have been added.
-/

@[expose] public section
noncomputable section
namespace ATSP.Scale
open ATSP.Certificate.Tour.Scales Finset

abbrev Charge := ℝ → Bool → ℝ

def expectation (μ : Law) (f : Charge) : ℝ :=
  avg μ (fun s => (f s false + f s true)/2)

variable {T : Finset ℚ} {ws : List Row} {ι : Type*}

theorem expectation_add (μ : Law) (f g : Charge) :
    expectation μ (fun s o => f s o + g s o) = expectation μ f + expectation μ g := by
  unfold expectation
  rw [← avg_add]
  exact avg_congr fun _ _ => by ring

theorem expectation_sum (μ : Law) (S : Finset ι) (f : ι → Charge) :
    expectation μ (fun s o => ∑ i ∈ S, f i s o) = ∑ i ∈ S, expectation μ (f i) := by
  unfold expectation
  rw [← avg_sum S μ (fun i s => (f i s false + f i s true)/2)]
  exact avg_congr fun _ _ => by simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]

theorem expectation_physical (μ : Law) (P : ℝ) :
    expectation μ (fun s _ => s*P) = P * first μ := by
  unfold expectation first
  rw [← avg_mul]
  exact avg_congr fun _ _ => by simp only [id_eq]; ring

namespace Distribution
variable (D : Distribution (ATSP.Scale.cuts T) ws)

/-- The compulsory budget plus an optional budget in at most one
orientation. The first atom receives no optional charge. -/
theorem descendant {A : ℝ} (ha : 0 ≤ A) (f : Charge)
    (initial : f 2 false + f 2 true ≤ 6*A)
    (other : ∀ s, 2 ≤ s → s < 3 → f s false + f s true ≤ 8*A) :
    expectation D.law f ≤ allowance * A := by
  obtain ⟨w,tail,ζ,_,hζ,hfirst⟩ := D.small_scale
  have inside := D.inside
  have total := D.total
  rw [hζ] at inside total
  have hh : Block ζ 2 3 := ⟨fun q hq => inside.range _ (List.mem_cons_of_mem _ hq),
    (List.pairwise_cons.mp inside.sorted).2⟩
  have nn : 0 ≤ fraction w.l := (inside.range _ List.mem_cons_self).2.2
  have value : mass ζ = 1 - fraction w.l := by
    rw [mass,avg_cons] at total
    simp only [mul_one] at total
    unfold mass
    linarith
  have upper : avg ζ (fun s => (f s false + f s true)/2) ≤ 4*A * (1 - fraction w.l) := by
    rw [← value, ← avg_const]
    apply hh.avg_mono
    intro s hs ht
    linarith only [other s hs ht]
  rw [expectation,hζ,avg_cons]
  change fraction w.l * ((f 2 false + f 2 true)/2) + _ ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_right hfirst ha)
  linarith only [upper,mul_le_mul_of_nonneg_left initial nn]

theorem ordinary {A L W : ℝ} (ha : 0 ≤ A) (hl : L ≤ A) (hw : W ≤ A)
    (f : Charge) (initial : ∀ o, f 2 o ≤ W + 2*L)
    (bounds : ∀ s, 2 ≤ s → s < 3 →
      (f s false ≤ W + 2*L ∧ f s true ≤ W + 4*L) ∨
      (f s true ≤ W + 2*L ∧ f s false ≤ W + 4*L)) :
    expectation D.law f ≤ allowance * A := by
  apply D.descendant ha
  · linarith only [hl,hw,initial false,initial true]
  · intro s hs ht
    rcases bounds s hs ht with ⟨u,v⟩ | ⟨u,v⟩ <;> linarith only [hl,hw,u,v]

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
    expectation D.law (value f T) ≤ meanBound ws * P + β * ∑ i ∈ S, A i := by
  have h := D.expectation_mono (f := value f T)
    (g := fun s o => s*P + ∑ i ∈ S, gate i s o) upper
  refine h.trans ?_
  rw [expectation_add D.law (fun s _ => s*P) (fun s o => ∑ i ∈ S, gate i s o),
    expectation_physical,expectation_sum,mul_comm P,mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right D.mean hp) (sum_le_sum bounds)

/-- A single endpoint test suffices for all nodes, with a possibly smaller
physical budget and an independent coverage budget as in (22). -/
theorem choose (S : Finset ι) (gate : ι → Charge) (A : ι → ℝ) (P C : ℝ)
    (f : Lines) (hp : 0 ≤ P) (cov : ∑ i ∈ S, A i ≤ C)
    (bounds : ∀ i ∈ S, expectation D.law (gate i) ≤ (allowance + 4*eps) * A i)
    (upper : ∀ s, 2 ≤ s → s < 3 → ∀ o, value f T s o ≤ s*P + ∑ i ∈ S, gate i s o) :
    ∃ p ∈ tests T, ∃ o, trial f T p o ≤
      207907096/100000000 * P + (717/200 + 4/100000000)*C := by
  obtain ⟨p,ht,o,h⟩ := D.exists_test f
  refine ⟨p,ht,o,(h.trans (D.sum_charges S gate A P _ f hp bounds upper)).trans ?_⟩
  have hf := D.factor
  unfold allowance eps at hf ⊢
  have hm : meanBound ws ≤ 207907096/100000000 := by linarith only [hf]
  linarith only [mul_le_mul_of_nonneg_right hm hp,cov]

theorem uniform (S : Finset ι) (gate : ι → Charge) (A : ι → ℝ) (P : ℝ)
    (f : Lines) (hp : 0 ≤ P) (cov : ∑ i ∈ S, A i ≤ P)
    (bounds : ∀ i ∈ S, expectation D.law (gate i) ≤ (allowance + 4*eps) * A i)
    (upper : ∀ s, 2 ≤ s → s < 3 → ∀ o, value f T s o ≤ s*P + ∑ i ∈ S, gate i s o) :
    ∃ p ∈ tests T, ∃ o, trial f T p o ≤ 5664071/1000000 * P := by
  obtain ⟨p,ht,o,h⟩ := D.choose S gate A P P f hp cov bounds upper
  exact ⟨p,ht,o,by linarith only [h]⟩

end Distribution

/-- The gate analysis may choose the distribution on the given finite set
of thresholds. No real arithmetic is used to enumerate the endpoint tests. -/
theorem certified_endpoint (T : Finset ℚ) (S : Finset ι) (f : Lines) (P : ℝ) (hp : 0 ≤ P)
    (cover : ∀ D : Distribution (cuts T) rows, ∃ (gate : ι → Charge) (A : ι → ℝ),
      (∑ i ∈ S, A i ≤ P) ∧
      (∀ i ∈ S, expectation D.law (gate i) ≤ (allowance + 4*eps) * A i) ∧
      ∀ s, 2 ≤ s → s < 3 → ∀ o, value f T s o ≤ s*P + ∑ i ∈ S, gate i s o) :
    ∃ p ∈ tests T, ∃ o, trial f T p o ≤ 5664071/1000000 * P := by
  obtain ⟨D⟩ := certified (cuts T)
  obtain ⟨gate,A,cov,bounds,upper⟩ := cover D
  exact D.uniform S gate A P f hp cov bounds upper

end ATSP.Scale
