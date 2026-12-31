/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.Forward
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The reversed median estimate with entry labels -/

@[expose] public section
namespace ATSP.Path
open Finset Prices Rank

variable {V E F : Type*} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V]
variable {s t : V} {x : Amount V} {R : Finset V} {hx : PathFeasible s t x}

theorem reverse_median (P : Ports V E) (Q : Ports V F) (hx : TourFeasible (closed P Q x))
    {w c : V → V → ℚ} {ψ : V → ℚ} {d : DirectedMetric V}
    (hd : Distances x w d) (hc : ∀ i j, 0 ≤ c i j)
    (he : ∀ i j, 0 < x (i,j) → c i j = w i j + ψ j - ψ i)
    {l b : E → ℚ} (hb : Medians P (reverseMetric d) l b)
    (hl : P.law.mean l ≤ 0) (h : V → ℚ) (hn : ∀ i, 0 ≤ h i)
    {A B L H : ℚ}
    (hψ : ∀ j, A ≤ ψ (P.loc j) + h (P.loc j) ∧ ψ (P.loc j) + h (P.loc j) ≤ B)
    (hm : ∀ j, L ≤ b j + h (P.loc j) ∧ b j + h (P.loc j) ≤ H) :
    72 / 25 * trialMean P (reverseMetric d) l b ≤ price c x +
      77 / 200 * (B - A) + 24 / 125 * H + 7 / 25 * (H - L) := by
  obtain ⟨d',hd',eq⟩ := hd.shift hc he
  let β (j : E) := b j + -ψ (P.loc j)
  have hr : TourFeasible (closed Q P (rev x)) := by
    rw [reverse_closed]
    exact rev_feasible hx
  have heq (i j) : (reverseMetric d).cost i j + -ψ j - -ψ i = (reverseMetric d').cost i j := by
    change d.cost j i + -ψ j - -ψ i = d'.cost j i
    rw [eq]; linarith
  have hs := sample_bound Q P hr (fun i j => c j i) (reverseMetric d')
    (fun i j e => hd'.arc j i e) hb.rows (β := β)
    (fun i j => (hb.cost (fun u => -ψ u) i j).trans_eq (heq _ _))
  have hw : P.law.mean b - P.law.mean l ≤ P.law.mean (residual l b) := by
    rw [← Ports.sub]
    exact P.law.mono fun j => le_max_right _ _
  have hp (j) : -B ≤ -ψ (P.loc j) - h (P.loc j) ∧ -ψ (P.loc j) - h (P.loc j) ≤ -A := by
    constructor <;> linarith [(hψ j).1,(hψ j).2]
  unfold β at hs
  rw [reverse_price] at hs
  rw [trialMean_eq]
  linarith [first_loss P b (fun u => -ψ u) h hn hp hm]

variable {Y : Shore {s,t} → ℚ} {π : V → ℚ} {c : DirectedMetric V}
variable {d : Metrics x} {K : ℚ} {f g : V → ℚ} {C : Chain hx R}

namespace Forward
variable (B : Forward C Y d K f)

noncomputable def trialValue (v : R) :=
  trialMean (entryPorts hx v.val).trim (reverseMetric (d v.val)) (B.l v) (B.trials v).b

noncomputable def scores : ℚ := ∑ v : R, (B.trials v).saving

theorem context_mean (peaks : Peaks hx d f g) (w : R) :
    (entryPorts hx w.val).trim.law.mean (B.l w) ≤ 0 := by
  obtain ⟨v,rfl⟩ := C.next.surjective w
  have he : (entryPorts hx (C.next v).val).trim.law.mean (B.l (C.next v)) =
      (exitPorts hx v.val).trim.law.mean (C.backCost d f v (B.trials v).stop) := by
    change (∑ a, (entryPorts hx (C.next v).val).trim.mass a * B.l (C.next v) a) =
      ∑ j, (exitPorts hx v.val).trim.mass j * C.backCost d f v (B.trials v).stop j
    rw [← Equiv.sum_comp (C.pair v)
      (fun a => (entryPorts hx (C.next v).val).trim.mass a * B.l (C.next v) a)]
    exact sum_congr rfl fun j _ => by rw [B.fixed,(C.matched v j).mass]
  rw [he]
  unfold Chain.backCost
  by_cases ht : t ∈ component x v.val
  · simp only [ht,ite_true,Ports.const,le_refl]
  · simp only [ht,ite_false,Ports.sub,Ports.const]
    apply sub_nonpos.mpr
    change (exitPorts hx v.val).trim.mean (fun u => (d v.val).cost u (B.trials v).stop) ≤ _
    rw [Ports.trim_mean]
    exact (peaks.exit _).1 _

theorem average (peaks : Peaks hx d f g) (hk : 0 ≤ K) (hn : ∀ A, 0 ≤ Y A) (v : R) :
    K * g v.val - f v.val - (B.trials v).saving ≤ B.trialValue v := by
  obtain ⟨i,hi⟩ := (peaks.entry v.val).2
  have h := (B.trials v).average hk (fun _ => half_nonneg hn _) i
  rw [← hi]
  rwa [Ports.trim_mean] at h

theorem height_le (peaks : Peaks hx d f g) (T : Table x Y) (hd : Internal Y d)
    (hn : ∀ A, 0 ≤ Y A) (v : R) (j : Entrances hx (C.next v).val) :
    (B.trials (C.next v)).height j ≤
      T.diameter (C.next v).val + (T.diameter v.val - f v.val) := by
  refine (B.trials (C.next v)).height_le (fun _ => half_nonneg hn _) (fun i k => ?_)
    (fun i => ?_) j
  · change (d _).cost k i + halfPrice Y i.val + halfPrice Y k.val ≤ _
    linarith [T.geometry hd hn (C.next v).val k i]
  obtain ⟨a,rfl⟩ := (C.pair v).surjective i
  rw [B.fixed,Chain.backCost]
  split
  · obtain ⟨u,hu⟩ := (peaks.exit v.val).2
    exact sub_nonneg.mpr (hu.symm.trans_le ((exitPorts hx v.val).mean_le fun k =>
      T.short hd hn v.val k u))
  · exact sub_le_sub (T.short hd hn _ _ _) le_rfl

theorem local_bound (H : System (terminals s t) (arcCost c) x Y π)
    (peaks : Peaks hx d f g) (hd : Internal Y d)
    {A E L U : ℚ} (v : R)
    (ha : Extremes (enterAdj Y π : Entrances hx v.val → ℚ) A E)
    (hm : Extremes (B.trials v).height L U) :
    72 / 25 * B.trialValue v ≤ innerCost x c v.val +
      77 / 200 * (E - A) + 24 / 125 * U + 7 / 25 * (U - L) := by
  have hclosed : TourFeasible (closed (entryPorts hx v.val).trim
      (exitPorts hx v.val).trim (interior (component x v.val) x)) := by
    rw [closed_trim]
    exact closed_feasible hx _
  exact reverse_median _ _ hclosed (hd v.val)
    (c := restrictCost (component x v.val) c.cost) (ψ := fun i => potential Y π i.val)
    (fun _ _ => c.nonneg _ _) (fun _ _ h => arc_cost H h) (B.trials v).medians
    (B.context_mean peaks v) (fun i => halfPrice Y i.val) (fun _ => half_nonneg H.nonneg _)
    ha.bounds hm.bounds

end Forward
end ATSP.Path
