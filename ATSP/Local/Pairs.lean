/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.LemmaEight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The common price inequalities (14) and (15)

The four pairs in (15) use the same test. When both sides are lists,
the two expectations are taken separately.
-/

@[expose] public section
namespace ATSP.Local
open Finset ATSP.Path Scale.Ports Certificate.Tour Rank

variable {V : Type*} [DecidableEq V] {T : Finset V} {v i s : V}
    {x : Amount V} {A : Finset (Finset V)} {Y : A → ℚ} {H L : View V}
    {a ξ u w F : ℚ} {D : V → ℚ} {P Q : Bundle V}

/-- Bracketed term in (15). -/
def paired (Y : A → ℚ) (L H : View V) := weighted Y (fun R => overlap (L R) (H R))

omit [DecidableEq V] in
theorem paired_swap (Y : A → ℚ) (L H : View V) : paired Y L H = paired Y H L := by
  refine sum_congr rfl fun R _ => ?_
  unfold overlap
  ring

theorem paired_le (hy : ∀ R, 0 ≤ Y R) (hl : Covers v A L) (hh : Covers v A H)
    (hu : u ≤ weighted Y L - weighted Y (central v)/2)
    (hw : w ≤ weighted Y H - weighted Y (central v)/2)
    {r t : View V} (hr : r = L ∨ r = virtual v L) (ht : t = H ∨ t = virtual v H) :
    paired Y r t ≤ joined Y L H u w := by
  have cmp : paired Y r t ≤ B*weighted Y (united L H) -
      (weighted Y L + weighted Y H - weighted Y (central v)) := by
    unfold paired weighted
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun R _ => ?_
    by_cases hv : v ∈ R.val
    · have h₁ := hl R.val R.property hv
      have h₂ := hh R.val R.property hv
      rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;>
        simp only [united,overlap,virtual,central,hv,ite_true,h₁,h₂,B,K] <;> linarith only [hy R]
    · rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;>
        simp only [united,overlap,virtual,central,hv,ite_false,B,K] <;> exact le_of_eq (by ring)
  unfold joined
  linarith only [cmp,hu,hw]

omit [DecidableEq V] in
theorem joined_comm (Y : A → ℚ) (H L : View V) (w u : ℚ) :
    joined Y L H u w = joined Y H L w u := by
  have eq : united L H = united H L := by
    funext R
    unfold united
    ring
  rw [joined,joined,eq,add_comm u w]

variable [Fintype V]

namespace Valid
variable (h : Valid x T v A P)
include h

theorem legal (i : Fin P.n) : Legal x T v A (P.row i).start (P.row i).tail :=
  ⟨(h.inward i).inside,h.simple i,h.once i⟩

theorem view_mean (R : Finset V) :
    virtual v P.visit R = ∑ i, P.weight i * virtual v (P.row i).indicator R := by
  by_cases hv : v ∈ R
  · simp only [virtual,hv,ite_true,← sum_mul,h.unit,one_mul]
  · simp only [virtual,hv,ite_false,Bundle.visit]

theorem virtual_mean (Y : A → ℚ) :
    weighted Y (virtual v P.visit) =
      ∑ i, P.weight i * weighted Y (virtual v (P.row i).indicator) := by
  simp only [weighted,h.view_mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun R _ => mul_left_comm _ _ _

theorem paired_mean (Y : A → ℚ) (H : View V) :
    paired Y (virtual v P.visit) H =
      ∑ i, P.weight i * paired Y (virtual v (P.row i).indicator) H := by
  unfold paired weighted
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin P.n)))]
  refine sum_congr rfl fun R _ => ?_
  let y := Y R
  let t := H R.val
  let z := fun i => virtual v (P.row i).indicator R.val
  have eq (i) : P.weight i * (y * overlap (z i) t) =
      (y*(K-B*t)) * (P.weight i*z i) + (y*K*t)*P.weight i := by
    unfold overlap
    ring
  change y * overlap (virtual v P.visit R.val) t = ∑ i, P.weight i * (y * overlap (z i) t)
  rw [h.view_mean]
  simp only [eq,sum_add_distrib,← mul_sum,h.unit]
  unfold z overlap
  ring

theorem paired_bound (Y : A → ℚ) (H : View V) (S : ℚ)
    (he : ∀ i, paired Y (virtual v (P.row i).indicator) H ≤ S) :
    paired Y (virtual v P.visit) H ≤ S := by
  rw [h.paired_mean]
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (h.positive i).le) ?_
  rw [← sum_mul,h.unit,one_mul]

/-- First two inequalities of (14), given the port bound on the mean
deficiency. The reversed graph gives the second inequality. -/
theorem weighted_bound (hy : ∀ R, 0 ≤ Y R)
    (low : ∀ s l, Legal x T v A s l → 1 - a - D s ≤ fare Y s l)
    (mean : gain (deficit P D) P.weight ≤ F) :
    1 - a - F ≤ weighted Y (virtual v P.visit) := by
  have le (i : Fin P.n) : 1 - a - deficit P D i ≤
      weighted Y (virtual v (P.row i).indicator) := by
    change _ ≤ weighted Y (virtual v (see (P.row i).start (P.row i).tail))
    rw [weighted_virtual (see_covers (h.legal i).route A)]
    exact (low _ _ (h.legal i)).trans ((h.legal i).price hy)
  have he := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (le i) (h.positive i).le)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.unit,one_mul] at he
  rw [h.virtual_mean]
  refine le_trans ?_ he
  have cmp : (∑ i, P.weight i * deficit P D i) ≤ F := by
    simpa only [gain,mul_comm (deficit P D _)] using mean
  linarith only [cmp]

theorem mean_of_best {cap u : Amount V} (D : V → ℚ)
    (hc : ∀ e, P.load e ≤ cap e) (best : Best cap (fun e => D e.2) 1 u) :
    gain (deficit P D) P.weight ≤ gain (fun e => D e.2) u := by
  rw [← portion_gain]
  exact best.optimal _ (portion_selection h.self_selection hc)

end Valid

end ATSP.Local
