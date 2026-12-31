/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Certificate.Tour.Envelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Admissibility of the gate entries

Every term X in the low-scale saving is at most three. The private
coupling represented by Vs uses a half selection conditional on the
output location. Its bound is proved before averaging.
-/

@[expose] public section
namespace ATSP.Certificate.Tour.Table

open ATSP.Scale.Ports Finset

variable {I O V : Type*} [Fintype I] [Fintype O] {s : Scales.Row}
    {L : Labels I V s} {R : Labels O V s} {G : Geometry V}

namespace Model

variable (M : Model L R G) (x₀ y₀ : V)

theorem private_le (v : V) : (M.value x₀ y₀ v).b + (M.value x₀ y₀ v).S ≤ 1 := by
  let z := (M.back v).half
  have hh : Selection L.up (1/2) z := (M.back v).top.toSelection
  have he : gain (L.arm (G.t v)) z ≤ G.outMax v * (1/2) := by
    rw [← hh.mass,mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (sub_le_self _ (G.range _ _).1) (hh.range i).1
  change 1-G.outMax v + 2 * gain (L.arm (G.t v)) z ≤ 1
  linarith only [he]

theorem private_avg : Vs.eval ((M.names x₀ y₀).point 0 0) ≤ 1 := by
  let N := M.names x₀ y₀
  have he := avg_le N.law (f := fun a => (N.realized t a).b + (N.realized t a).S)
    (b := 1) (fun _ => M.private_le x₀ y₀ _)
  rw [avg_add] at he
  change (profile (N.point 0 0) t).b + (profile (N.point 0 0) t).S ≤ 1
  rw [N.point_profile]
  exact he

theorem D1_le : D1.eval ((M.names x₀ y₀).point 0 0) ≤ 1 := by
  have hd := M.distances x₀ y₀
  change (t.into .u).eval _ ≤ 1
  rw [into_eq,Names.point_profile,← hd.in_eq]
  exact hd.upper _ _

theorem D2_le : D2.eval ((M.names x₀ y₀).point 0 0) ≤ 1 := by
  have hd := M.distances x₀ y₀
  change (u.into .t).eval _ ≤ 1
  rw [into_eq,Names.point_profile,← hd.in_eq]
  exact hd.upper _ _

theorem x_le (i j : V) (k : Code) :
    xAt ((M.names x₀ y₀).point 0 0) (M.value x₀ y₀ i) (M.value x₀ y₀ j) k ≤ 3 := by
  let z := (M.names x₀ y₀).point 0 0
  have hl : (M.value x₀ y₀ j).l ≤ 1 := (M.value_box x₀ y₀ j 10).2
  have hk : (M.value x₀ y₀ i).k ≤ 1 := (M.value_box x₀ y₀ i 8).2
  have hf : (M.value x₀ y₀ i).f ≤ 1 := (M.value_box x₀ y₀ i 7).2
  have hg : (M.value x₀ y₀ j).g ≤ 1 := (M.value_box x₀ y₀ j 9).2
  have ht : t.b.eval z ≤ 1 := (M.point_box x₀ y₀ _).2
  have hu : u.a.eval z ≤ 1 := (M.point_box x₀ y₀ _).2
  have h1 := M.D1_le x₀ y₀
  have h2 := M.D2_le x₀ y₀
  have hd := M.distances x₀ y₀
  have hv := hd.vw 0 0
  have hw := hd.vz 0 0
  have hs := M.private_avg x₀ y₀
  have h₀ : D1.eval z + D2.eval z ≤ 3 := by linarith only [h1,h2]
  have three {a b c : ℚ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
      a+b+c ≤ 3 := by linarith only [ha,hb,hc]
  cases k
  · exact h₀
  · exact h₀
  · exact h₀
  · exact h₀
  · exact three h1 hl ht
  · exact three h1 hk hu
  · exact three h1 hl hw
  · exact three h1 hk hv
  · exact three hf hg h2
  · exact three hf hg hs
  · exact three hf hg hv

end Model

theorem yAt_nonneg {i j : Profile} (hi : i.Box) (hj : j.Box) (k : Code) : 0 ≤ yAt i j k := by
  cases k
  · exact (hi 4).1
  · exact (hj 5).1
  · exact add_nonneg (hi 11).1 (hj 12).1
  · exact add_nonneg (hi 13).1 (hj 14).1
  · exact (hi 4).1
  · exact (hj 5).1
  · exact (hi 11).1
  · exact (hj 14).1
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

theorem zAt_nonneg {i j : Profile} (hi : i.Box) (hj : j.Box) (k : Code) : 0 ≤ zAt i j k := by
  cases k <;> simp only [zAt,le_refl]
  · exact (hj 12).1
  · exact (hi 13).1

end ATSP.Certificate.Tour.Table
