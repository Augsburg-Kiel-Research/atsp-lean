/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Crossing
public import ATSP.Scale.Selections
public import ATSP.Certificate.Tour.Elimination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The common-image inequality of Lemma 8

A portion of the prefix list is pushed back to the original port labels.
The same sorted portion controls every height, so all three bounds from
Lemma 7 apply to the sum of deficiencies.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Network Prices Scale.Ports Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {T R : Finset V} {v i j s : V}
    {x : Amount V} {A : Finset (Finset V)} {W : Image A v → ℚ} {L Q : Bundle V}

/-- Total of the selected prefix pieces on one label. -/
def portion (L : Bundle V) (z : Fin L.n → ℚ) (e : V × V) : ℚ :=
  ∑ i, if (L.row i).label = e then z i else 0

def deficit (L : Bundle V) (D : V → ℚ) (i : Fin L.n) := D (L.row i).start

theorem portion_gain (L : Bundle V) (z : Fin L.n → ℚ) (D : V → ℚ) :
    gain (fun e : V × V => D e.2) (portion L z) = gain (deficit L D) z := by
  simp only [gain,portion,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (L.row i).label]
  · rw [ite_eq_left rfl]
    rfl
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]
  · simp

theorem portion_selection {z : Fin L.n → ℚ} {γ : ℚ} {cap : Amount V}
    (hz : Selection L.weight γ z) (hc : ∀ e, L.load e ≤ cap e) :
    Selection cap γ (portion L z) := by
  refine ⟨fun e => ⟨sum_nonneg (fun i _ => ?_),le_trans ?_ (hc e)⟩,?_⟩
  · split
    · exact (hz.range i).1
    · exact le_rfl
  · refine sum_le_sum fun i _ => ?_
    split
    · exact (hz.range i).2
    · exact le_rfl
  · unfold portion
    rw [sum_comm]
    simpa using hz.mass

structure Portions (L : Bundle V) (D : V → ℚ) (F C : ℚ) : Prop where
  bound : ∀ γ, γ ≤ 1/2 → ∀ z, Selection L.weight γ z →
    gain (deficit L D) z ≤ F ∧ gain (deficit L D) z ≤ C ∧
      gain (deficit L D) z ≤ C + (1 - 2*γ)*(C-F)

theorem portions {up lo u z : Amount V} {D : V → ℚ} {r d g E : ℚ}
    (hc : ∀ e, L.load e ≤ up e + lo e)
    (h : Half up (fun e => D e.2) z r) (hf : ∀ i, 0 ≤ D i ∧ D i ≤ 1)
    (hl : ∀ i, 0 ≤ lo i) (hx : Best (fun i => up i + lo i) (fun e => D e.2) 1 u)
    (law : gain (fun e => D e.2) lo = d*g) (hg : 0 ≤ g) (hd : d ≤ E) :
    Portions L D (gain (fun e => D e.2) u) (2 * gain (fun e => D e.2) z / 2 + E*(g*(1-r))) := by
  refine ⟨fun γ hγ y hy => ?_⟩
  have cmp := (h.lemma_seven (fun e => hf e.2) hl hx law hg hd).2 γ hγ _
    (portion_selection hy hc)
  rw [portion_gain] at cmp
  exact cmp

namespace Valid
variable (h : Valid x T v A L)
include h

theorem self_selection : Selection L.weight 1 L.weight :=
  ⟨fun i => ⟨(h.positive i).le,le_rfl⟩,h.unit⟩

theorem visit_nn (R : Finset V) : 0 ≤ L.visit R :=
  sum_nonneg fun i _ => mul_nonneg (h.positive i).le (hit_nonneg _ _ _)

theorem visit_le (R : Finset V) : L.visit R ≤ 1 := by
  exact (sum_le_sum (s := univ) (fun i _ =>
    mul_le_of_le_one_right (h.positive i).le (hit_le R (L.row i).start (L.row i).tail))).trans_eq
      h.unit

/-- The noncentral part of the interval bound before summing over H.
The chosen distances, shortest paths, and farthest predecessor are all
independent of the parameter c. -/
theorem image_bound (hs : Shores x T A) (hw : ∀ M, 0 ≤ W M)
    (pair : ∀ R ∈ A, v ∉ R → L.visit R + Q.visit R ≤ 1)
    (d : Dist x T v A W) {D : V → ℚ} {G k c F C : ℚ}
    (hd : ∀ i ∈ T, 0 ≤ D i) (hk : 0 < k) (hc : 1 ≤ c)
    (low : ∀ i ∈ T, G - k*D i ≤ d.d i)
    (far : ∃ i ∈ T, D i = 0) (portion : Portions L D F C) :
    ∀ D₀, D₀ = F ∨ D₀ = C ∨ D₀ = C + (1-1/c)*(C-F) →
    (∑ M, W M * phi c (Q.visit M.val)) ≤ (∑ M, W M) - G + k*c*D₀ := by
  have reach (r) (pr : 0 < r) (hr : r ≤ G) :
      ∃ M, active (d.level-W) d.level r M := by
    obtain ⟨i,hi,he⟩ := far
    obtain ⟨l,hl,_⟩ := d.witness _ hi
    have le := low i hi
    rw [he,mul_zero,sub_zero] at le
    obtain ⟨M,hm,_⟩ := d.crossing hs hw hl.admissible pr (hr.trans le)
    exact ⟨_,hm⟩
  let P (i : Fin L.n) (M : Image A v) := (L.row i).indicator M.val
  have valid (i : Fin L.n) : Admissible x T v A (L.row i).start (L.row i).tail :=
    ⟨(h.inward i).inside,fun R hr _ => h.once i R hr⟩
  have paths (i : Fin L.n) (r) (pr : 0 < r) (hr : r ≤ G - k*deficit L D i) :
      ∃ M, active (d.level-W) d.level r M ∧ P i M = 1 :=
    d.crossing hs hw (valid i) pr (hr.trans (low _ (valid i).route.start))
  obtain ⟨z,hz,bound⟩ := interval_bound (q := fun M : Image A v => Q.visit M.val)
    (P := P) (fun i => (h.positive i).le) h.unit (fun i M => hit_nonneg _ _ _)
    (fun M => pair _ M.priced M.misses) hk hc
    (fun i => hd _ (valid i).route.start) hw reach paths
  have cp : 0 < c := by linarith
  have hγ : 1/(2*c) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : 2*(1/(2*c)) = 1/c := by
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) cp.ne']
    ring
  obtain ⟨hF,hC,h3⟩ := portion.bound _ hγ z hz
  rw [he] at h3
  intro D₀ hd₀
  refine bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hk.le cp.le)) _)
  rcases hd₀ with rfl|rfl|rfl
  · exact hF
  · exact hC
  · exact h3

end Valid
end ATSP.Local
