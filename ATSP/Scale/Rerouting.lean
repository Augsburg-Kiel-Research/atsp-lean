/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Scale.Selections
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Label amounts in Lemma 4

The head and tail label types may differ. The same formulas work for a
fixed half, a distinct optimal half chosen for each tail, or the reverse
rerouting with interchanged labels. All equalities are on the original
labels, including labels of zero capacity.
-/

@[expose] public section
namespace ATSP.Scale.Ports
open Finset
variable {A B K : Type*} [Fintype A] [Fintype B] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]

structure Probability (p : A → K) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def normalize (p : A → K) (m : K) (i : A) : K := p i / m

def coupling (d : K) (p : A → K) (q : A → B → K) (i : A) (j : B) : K :=
  d * p i * q i j

def mixture (p : A → K) (q : A → B → K) (j : B) : K := ∑ i, p i * q i j

variable {p : A → K} {q : B → K} {z : A → B → K} {d e s τ : K}

omit [IsStrictOrderedRing K] [Fintype A] [LinearOrder K] in
theorem normalize_eq (p : A → K) (hd : d ≠ 0) (i : A) :
    d * normalize p d i = p i := by
  exact mul_div_cancel₀ _ hd

theorem normalize_probability (hp : ∀ i, 0 ≤ p i) (hd : 0 < d) (hm : ∑ i, p i = d) :
    Probability (normalize p d) := by
  refine ⟨fun i => div_nonneg (hp i) hd.le,?_⟩
  simp only [normalize,div_eq_mul_inv,← sum_mul,hm,mul_inv_cancel₀ hd.ne']

theorem Probability.le (h : Probability p) (i : A) : p i ≤ 1 :=
  (single_le_sum (f := p) (fun j _ => h.nn j) (mem_univ i)).trans_eq h.total

theorem Probability.scale (h : Probability p) (hd : 0 ≤ d) (ht : d ≤ e) :
    Selection (fun i => e*p i) d (fun i => d*p i) := by
  refine ⟨fun i => ⟨mul_nonneg hd (h.nn i),mul_le_mul_of_nonneg_right ht (h.nn i)⟩,?_⟩
  rw [← mul_sum,h.total,mul_one]

/-- Selection on a high scale, or proportional reservation on a low scale. -/
theorem proportional (hq : ∀ j, 0 ≤ q j) (he : 0 < e) (hm : ∑ j, q j = e)
    (hd : 0 ≤ d) (ht : d ≤ e) :
    Selection q d (fun j => d * normalize q e j) := by
  have h := (normalize_probability hq he hm).scale hd ht
  simpa only [normalize_eq q he.ne'] using h

omit [Fintype A] [IsStrictOrderedRing K] in
theorem coupled_rows (p : A → K) (hz : ∀ i, Probability (z i)) (d : K) (i : A) :
    ∑ j, coupling d p z i j = d * p i := by
  unfold coupling
  rw [← mul_sum,(hz i).total,mul_one]

omit [IsStrictOrderedRing K] [Fintype B] [LinearOrder K] in
theorem coupled_cols (p : A → K) (z : A → B → K) (d : K) (j : B) :
    ∑ i, coupling d p z i j = d * mixture p z j := by
  simp only [coupling,mixture,mul_assoc,mul_sum]

theorem Probability.mixture (hp : Probability p) (hz : ∀ i, Probability (z i)) :
    Probability (Ports.mixture p z) := by
  refine ⟨fun j => sum_nonneg fun i _ => mul_nonneg (hp.nn i) ((hz i).nn j),?_⟩
  unfold Ports.mixture
  rw [sum_comm]
  simp only [← mul_sum,fun i => (hz i).total,mul_one,hp.total]

theorem Probability.scaled_bounds (hp : Probability p) (hz : ∀ i, Probability (z i))
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s*d ≤ 1) (i : A) (j : B) :
    0 ≤ s * coupling d p z i j ∧ s * coupling d p z i j ≤ 1 := by
  have po := hp.nn i
  have zo := (hz i).nn j
  unfold coupling
  rw [← mul_assoc,← mul_assoc]
  refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hs hd) po) zo,?_⟩
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hs hd) po) ((hz i).le j)).trans
    ((mul_le_of_le_one_right (mul_nonneg hs hd) (hp.le i)).trans ht)

omit [IsStrictOrderedRing K] [LinearOrder K] in
/-- The inside and outside fixed transitions can be priced independently
by applying this identity to each direction of the cost function. -/
theorem coupled_cost (d : K) (p : A → K) (z : A → B → K) (f : A → B → K) :
    ∑ i, ∑ j, coupling d p z i j * f i j =
      d * ∑ i, p i * ∑ j, z i j * f i j := by
  simp only [coupling,mul_sum,mul_assoc]

/-- Product reservation in Step 1, with all marginals on labels. -/
theorem reserve (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hd : 0 < d) (ht : d ≤ e)
    (hm : ∑ i, p i = d) (hn : ∑ j, q j = e) :
    let M := coupling d (normalize p d) (fun _ => normalize q e)
    (∀ i j, M i j = p i * q j / e) ∧
    (∀ i, ∑ j, M i j = p i) ∧
    (∀ j, ∑ i, M i j = d * normalize q e j) ∧
    Selection q d (fun j => ∑ i, M i j) := by
  let M := coupling d (normalize p d) (fun _ => normalize q e)
  have he := hd.trans_le ht
  have pp := normalize_probability hp hd hm
  have pq := normalize_probability hq he hn
  have col (j : B) : ∑ i, M i j = d * normalize q e j := by
    unfold M
    rw [coupled_cols,mixture,← sum_mul,pp.total,one_mul]
  refine ⟨fun i j => ?_,fun i => ?_,col,?_⟩
  · rw [coupling,normalize_eq _ hd.ne',normalize,mul_div_assoc]
  · exact (coupled_rows _ (fun _ => pq) _ i).trans (normalize_eq p hd.ne' i)
  · change Selection q d (fun j => ∑ i, M i j)
    simp only [col]
    exact proportional hq he hn hd.le ht

theorem Selection.double {cap : A → K} (h : Selection cap (1/2) p) :
    Probability (fun i => 2*p i) ∧ ∀ i, 2*p i ≤ 2*cap i := by
  refine ⟨⟨fun i => mul_nonneg (by norm_num) (h.range i).1,?_⟩,fun i =>
    mul_le_mul_of_nonneg_left (h.range i).2 (by norm_num)⟩
  rw [← mul_sum,h.mass]
  norm_num

/-- Step 4 works up to the left limit d = τ. The remaining compulsory
selection may have mass zero. -/
theorem reroute {cap : B → K} (hp : Probability p) (hz : ∀ i, Probability (z i))
    (hc : ∀ i j, z i j ≤ 2 * cap j) (hd : 0 ≤ d) (ht : d ≤ τ) (hs : τ ≤ 1/2) :
    let Z := mixture p z
    let M := coupling d p z
    Selection cap τ (fun j => τ * Z j) ∧
    Selection cap (τ-d) (fun j => (τ-d) * Z j) ∧
    (∀ i, ∑ j, M i j = d*p i) ∧
    (∀ j, ∑ i, M i j = d*Z j) ∧
    (∀ j, (τ-d)*Z j + ∑ i, M i j = τ*Z j) := by
  have hm := hp.mixture hz
  have hcap (j : B) : (1/2)*mixture p z j ≤ cap j := by
    have le : mixture p z j ≤ ∑ i, p i * (2 * cap j) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i j) (hp.nn i)
    rw [← sum_mul,hp.total,one_mul] at le
    linarith
  have sel (m : K) (h0 : 0 ≤ m) (h1 : m ≤ 1/2) :
      Selection cap m (fun j => m * mixture p z j) := by
    have h := hm.scale h0 h1
    exact ⟨fun j => ⟨(h.range j).1,(h.range j).2.trans (hcap j)⟩,h.mass⟩
  refine ⟨sel _ (hd.trans ht) hs,sel _ (sub_nonneg.mpr ht) (by linarith),
    coupled_rows p hz d,coupled_cols p z d,?_⟩
  intro j
  rw [coupled_cols]
  ring

/-- The maximum is taken separately at each tail before taking its mean.
The conditional laws implementing the maximum all satisfy the capacity
bound required by the rerouting theorem. -/
theorem conditional_half {cap : B → K} (hc : ∀ j, 0 ≤ cap j) (hm : 1/2 ≤ ∑ j, cap j)
    (d : K) (p : A → K) (f : A → B → K) (b : A → K) :
    ∃ z : A → B → K,
      (∀ i, Probability (z i)) ∧ (∀ i j, z i j ≤ 2*cap j) ∧
      (∀ i y, Selection cap (1/2) y → 2 * gain (f i) y ≤ gain (f i) (z i)) ∧
      ∑ i, ∑ j, coupling d p z i j * (b i + f i j) =
        d * ∑ i, p i * (b i + gain (f i) (z i)) := by
  choose x hx using (fun i => exists_best cap (f i) hc (by norm_num : (0 : K) < 1/2) hm)
  let z (i : A) (j : B) := 2 * x i j
  have hz (i : A) : Probability (z i) := (hx i).1.toSelection.double.1
  refine ⟨z,hz,fun i => (hx i).1.toSelection.double.2,fun i y hy => ?_,?_⟩
  · have eq : gain (f i) (z i) = 2 * gain (f i) (x i) := by
      rw [gain,gain,mul_sum]
      exact sum_congr rfl fun _ _ => by unfold z; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left ((hx i).1.optimal _ hy) (by norm_num)
  · rw [coupled_cost d p z (fun i j => b i + f i j)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show (∑ j, z i j * (b i + f i j)) = b i + gain (f i) (z i) by
      simp only [add_mul,sum_add_distrib,← mul_sum,(hz i).total,mul_one,gain,mul_comm (z i _)]]

end ATSP.Scale.Ports
