/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.PortPrices
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # One potential for each interior symbol and one for the exterior -/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V E F : Type*} [Fintype E] [Fintype F] {n : ℕ} [NeZero n]

/-- At each vertex the potential p is the best of n translated distance
functions. The gap gᵢ records the loss from ignoring symbol i. The function
h is the contribution of the exterior itself to the original maximum. -/
structure Gaps (P : Ports V E) (Q : Ports V F) (d : DirectedMetric V) (z : Fin n → V)
    (α : E → ℚ) (β : F → ℚ) (a b : Fin n → ℚ)
    (p h : V → ℚ) (g : Fin n → V → ℚ) : Prop where
  slack : ∀ u v, 0 ≤ d.cost u v + (p v - p u)
  step : ∀ i u v, g i v - g i u ≤ d.cost u v + (p v - p u)
  nonneg : ∀ i u, 0 ≤ g i u
  unique : ∀ v, ∃ i, ∀ j, j ≠ i → g j v = 0
  internal : ∀ i j, i ≠ 0 → i ≠ j → a i + b i ≤ g i (z i) - g j (z i)
  outside : ∀ v, h v ≤ p v
  other : ∀ i v, i ≠ 0 → g i v ≤ p v - h v
  entry : ∀ e, a 0 + α e ≤ h (P.loc e)
  exit : ∀ f, p (Q.loc f) - g 0 (Q.loc f) ≤ -(b 0 + β f)

theorem PortPrices.gaps {P : Ports V E} {Q : Ports V F} {d : DirectedMetric V}
    {z : Fin n → V} {α : E → ℚ} {β : F → ℚ} {a b : Fin n → ℚ}
    (prices : PortPrices P Q d z α β a b) (hn : 2 ≤ n) :
    ∃ p h g, Gaps P Q d z α β a b p h g := by
  have : Nonempty E := P.nonempty
  choose e _ he using fun v =>
    exists_max_image univ (fun j => a 0 + α j - d.cost (P.loc j) v) univ_nonempty
  let h (v : V) := a 0 + α (e v) - d.cost (P.loc (e v)) v
  let w (i : Fin n) (v : V) := if i = 0 then h v else a i - d.cost (z i) v
  have h' (i : Fin n) : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),card_fin]
    omega
  choose best _ hbest using fun v => exists_max_image univ (fun j => w j v) univ_nonempty
  choose alt halt hmax using fun i v => exists_max_image (univ.erase i) (fun j => w j v) (h' i)
  let p (v : V) := w (best v) v
  let q (i : Fin n) (v : V) := w (alt i v) v
  let g (i : Fin n) (v : V) := p v - q i v
  have upper (i : Fin n) (v : V) : w i v ≤ p v := hbest v i (mem_univ _)
  have lower {j i : Fin n} (hji : j ≠ i) (v : V) : w j v ≤ q i v :=
    hmax i v j (mem_erase.mpr ⟨hji,mem_univ _⟩)
  have ne (i : Fin n) (v : V) : alt i v ≠ i := (mem_erase.mp (halt i v)).1
  have step (i : Fin n) (u v : V) : w i u ≤ w i v + d.cost u v := by
    by_cases hi : i = 0
    · simp only [w,hi,ite_true,h]
      linarith [he v (e u) (mem_univ _), d.triangle (P.loc (e u)) u v]
    · simp only [w,hi,ite_false]
      linarith [d.triangle (z i) u v]
  refine ⟨p,h,g,?_,?_,fun i u => sub_nonneg.mpr (upper _ _),?_,?_,?_,?_,?_,?_⟩
  · intro u v
    have hu : p u ≤ p v + d.cost u v :=
      (step (best u) u v).trans (add_le_add_left (upper _ _) _)
    linarith
  · intro i u v
    have hu : q i u ≤ q i v + d.cost u v :=
      (step (alt i u) u v).trans (add_le_add_left (lower (ne i u) v) _)
    unfold g
    linarith
  · intro v
    refine ⟨best v,fun j hj => sub_eq_zero.mpr ?_⟩
    exact le_antisymm (lower (Ne.symm hj) v) (upper _ _)
  · intro i j hi hij
    have hqi : q i (z i) ≤ -b i := by
      by_cases hj : alt i (z i) = 0
      · simp only [q,w,hj,ite_true,h]
        linarith [prices.entry (e (z i)) i hi]
      · simp only [q,w,hj,ite_false]
        linarith [prices.internal _ _ hj hi (ne i (z i))]
    have hqj : a i ≤ q j (z i) := by
      simpa only [w,hi,ite_false,d.diag,sub_zero] using lower hij (z i)
    unfold g
    linarith
  · intro v
    simpa only [w,ite_true] using upper 0 v
  · intro i v hi
    have hu : h v ≤ q i v := by simpa only [w,ite_true] using lower (Ne.symm hi) v
    exact sub_le_sub_left hu _
  · intro j
    simpa only [d.diag,sub_zero,h] using he (P.loc j) j (mem_univ _)
  · intro f
    have hh := ne 0 (Q.loc f)
    simp only [g,sub_sub_cancel,q,w,hh,ite_false]
    linarith [prices.exit _ f hh]

end ATSP.Path
