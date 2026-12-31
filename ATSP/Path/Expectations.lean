/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.PivotBound
public import ATSP.Path.PivotTrials
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Averaged endpoint rows for the two lower ports -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open ATSP.Certificate.Tour.Table ATSP.Scale.Ports

variable {I O : Type*} [Fintype I] [Fintype O] {μ : I → ℚ} {ν : O → ℚ}
    {X Y ξ δ : ℚ}

def mean (μ : I → ℚ) (p : I → Point) : Point :=
  ⟨avg μ fun i => (p i).a,avg μ fun i => (p i).b,avg μ fun i => (p i).F,avg μ fun i => (p i).J⟩

theorem tests_mean (hμ : Probability μ) {p : I → Point} (h : ∀ i, (p i).Tests ξ) :
    (mean μ p).Tests ξ := by
  intro z g hg hz
  have ha := avg_le hμ fun i => h i z g hg hz
  simp only [avg_add,avg_mul,avg_sub,avg_const hμ] at ha
  exact ha

set_option maxHeartbeats 450000 in
theorem vertex_mean (hμ : Probability μ) {p : I → Point} (hv : ∀ i, Vertex (p i) X Y δ ξ) :
    Vertex (mean μ p) X Y δ ξ := by
  have hi := avg_mono hμ (fun i => (hv i).i)
  have hj := avg_mono hμ (fun i => (hv i).j)
  have ho := avg_mono hμ (fun i => (hv i).o)
  have ht := avg_mono hμ (fun i => (hv i).t)
  simp only [Point.before,Point.after,avg_add,avg_mul,avg_sub,avg_const hμ] at hi hj ho ht
  exact ⟨⟨tests_mean (p := p) hμ (fun i => (hv i).rows.1),
    tests_mean (p := fun i => (p i).flip) hμ (fun i => (hv i).rows.2)⟩,hi,hj,ho,ht⟩

theorem commute (μ : I → ℚ) (ν : O → ℚ) (f : I → O → ℚ) :
    avg μ (fun i => avg ν (f i)) = avg ν (fun j => avg μ fun i => f i j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem forward_mean (hμ : Probability μ) (hν : Probability ν) {p : I → Point} {q : O → Point}
    {s : I → O → ℚ}
    (hi : ∀ i j, (p i).before 0.5 + (q j).after 0.22 + 0.22*δ ≤ h + K*s i j) :
    (mean μ p).before 0.5 + (mean ν q).after 0.22 + 0.22*δ ≤
      h + K*avg μ (fun i => avg ν (s i)) := by
  have ht := avg_mono hμ fun i => avg_mono hν fun j => hi i j
  simp only [Point.before,Point.after,avg_add,avg_mul,avg_const hμ,avg_const hν] at ht
  exact ht

theorem backward_mean (hμ : Probability μ) (hν : Probability ν) {p : I → Point} {q : O → Point}
    {s : O → I → ℚ} {f : O → ℚ} {g : I → ℚ} {D : ℚ}
    (hi : ∀ j i, (q j).a + (p i).b + rate/2*((q j).F+(p i).J+δ-(f j+g i)/2) ≤ h + K*s j i)
    (hf : avg ν f = D - (mean ν q).a) (hg : avg μ g = D - (mean μ p).b)
    (he : δ = D + avg ν (fun j => avg μ (s j))) :
    let E := avg ν (fun j => avg μ (s j))
    (mean ν q).a + (mean μ p).b + rate/2*((mean ν q).F+(mean μ p).J+E+
      ((mean ν q).a+(mean μ p).b)/2) ≤ h + K*E := by
  have ht := avg_mono hν fun j => avg_mono hμ fun i => hi j i
  simp only [avg_add,avg_sub,avg_div,avg_mul,avg_const hμ,avg_const hν] at ht
  intro E
  have heq : δ-(avg ν f+avg μ g)/2 = E+((mean ν q).a+(mean μ p).b)/2 := by
    rw [hf,hg,he]
    unfold E
    ring
  rw [add_assoc _ E,← heq,← add_sub_assoc]
  exact ht

end ATSP.Path.Short
