/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.PortGaps
public import ATSP.Path.Transport
import ATSP.Path.GapFlow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Fractional assignment through one exterior symbol (Lemma 18)

We first minimize over the permutation for each label pair. The remaining
transportation problem preserves both marginals. Its dual is bounded by the
cost of the internal arcs using disjoint gap functions, including a gap at
the exterior itself. This avoids splitting off the vertices one by one.
-/

@[expose] public section
namespace ATSP.Path
open Finset

variable {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]
variable {n : ℕ} [NeZero n]

theorem PortPrices.bound {P : Ports V E} {Q : Ports V F} {d : DirectedMetric V}
    {z : Fin n → V} {α : E → ℚ} {β : F → ℚ} {a b : Fin n → ℚ}
    (prices : PortPrices P Q d z α β a b) (hn : 2 ≤ n)
    {x : Amount V} (hx : TourFeasible (closed P Q x))
    (c : V → V → ℚ) (hc : ∀ i j, 0 < x (i,j) → d.cost i j ≤ c i j) :
    (∑ e, P.mass e * α e) + (∑ f, Q.mass f * β f) ≤ price c x := by
  obtain ⟨p,h,g,hg⟩ := prices.gaps hn
  have : Nonempty V := ⟨z 0⟩
  obtain ⟨v,_,hmax⟩ := exists_max_image univ (g 0) univ_nonempty
  let K := g 0 v
  have hK : 0 ≤ K := hg.nonneg _ _
  have top (u : V) : g 0 u ≤ K := hmax u (mem_univ _)
  let w : Option V → Option V → ℚ
    | none, none => 0
    | none, some j => p j - h j
    | some i, none => K - g 0 i
    | some i, some j => d.cost i j + (p j - p i)
  let G (i : Fin n) : Option V → ℚ
    | none => if i = 0 then K else 0
    | some j => g i j
  let Z (i : Fin n) : Option V := if i = 0 then none else some (z i)
  let s (i : Fin n) := a i + b i + if i = 0 then K - (a 0 + b 0) else 0
  have hw : ∀ i j, 0 ≤ w i j := by
    rintro (_|i) (_|j)
    · exact le_rfl
    · exact sub_nonneg.mpr (hg.outside _)
    · exact sub_nonneg.mpr (top _)
    · exact hg.slack _ _
  have hs : ∀ i u v, G i v - G i u ≤ w u v := by
    rintro i (_|u) (_|j)
    · rw [sub_self]
    · by_cases hi : i = 0
      · subst i
        change g 0 j - (if (0 : Fin n) = 0 then K else 0) ≤ p j - h j
        rw [ite_eq_left rfl]
        exact (sub_nonpos.mpr (top j)).trans (sub_nonneg.mpr (hg.outside _))
      · simpa only [G,w,hi,ite_false,sub_zero] using hg.other i j hi
    · by_cases hi : i = 0
      · subst i
        simp [G,w]
      · simp only [G,w,hi,ite_false]
        linarith [hg.nonneg i u, top u]
    · exact hg.step _ _ _
  have hnon : ∀ i u, 0 ≤ G i u := by
    rintro i (_|u)
    · by_cases hi : i = 0 <;> simp [G,hi,hK]
    · exact hg.nonneg _ _
  have huniq : ∀ u, ∃ i, ∀ j, j ≠ i → G j u = 0 := by
    rintro (_|u)
    · exact ⟨0,fun j hj => ite_eq_right hj⟩
    · exact hg.unique u
  have ht (i j : Fin n) (hij : i ≠ j) : s i ≤ G i (Z i) - G j (Z i) := by
    by_cases hi : i = 0
    · subst i
      simp only [s,Z,G,ite_true,Ne.symm hij,ite_false]
      linarith
    · simpa only [s,Z,G,hi,ite_false,add_zero] using hg.internal i j hi hij
  have lower := gap_bound hx w Z hn G s hw hs hnon huniq ht
  simp only [s,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at lower
  have upper : price w (closed P Q x) ≤
      (-a 0 - ∑ e, P.mass e * α e) + (K - b 0 - ∑ f, Q.mass f * β f) + price c x := by
    refine closed_bound P Q x hx w p c α β (-a 0) (K - b 0) ?_ ?_ ?_
    · intro e
      change p (P.loc e) - h (P.loc e) ≤ _
      linarith [hg.entry e]
    · intro f
      change K - g 0 (Q.loc f) ≤ _
      linarith [hg.exit f]
    · intro i j hij
      exact add_le_add_left (hc i j hij) _
  linarith [prices.value]

/-- Lemma 18 for an arbitrary number of internal symbols. Number the
exterior zero and give it an arbitrary unused location in z. All remaining
locations, including repetitions, are allowed. The internal distances d
may be the lengths of shortest directed support walks. -/
theorem exterior_assignment (P : Ports V E) (Q : Ports V F) {x : Amount V}
    (hx : TourFeasible (closed P Q x)) (c : V → V → ℚ) (d : DirectedMetric V)
    (hc : ∀ i j, 0 < x (i,j) → d.cost i j ≤ c i j)
    (z : Fin n → V) (hn : 2 ≤ n) :
    ∃ (r : E × F → ℚ) (σ : E × F → Equiv.Perm (Fin n)),
      Coupling P.mass Q.mass r ∧ (∑ a, r a = 1) ∧ (∀ a i, σ a i ≠ i) ∧
      ∑ a, r a * tourCost d z (P.loc a.1) (Q.loc a.2) (σ a) ≤ price c x := by
  let w (a : E × F) := transition d z (P.loc a.1) (Q.loc a.2)
  choose σ y b hs hm _ using fun a => Cover.off_diagonal (w a) (transition_nonneg _ _ _ _) hn
  let cost (a : E × F) := tourCost d z (P.loc a.1) (Q.loc a.2) (σ a)
  have hnC (a : E × F) : 0 ≤ cost a := sum_nonneg fun _ _ => transition_nonneg _ _ _ _ _ _
  have dual (α : E → ℚ) (β : F → ℚ) (hd : ∀ e f, α e + β f ≤ cost (e,f)) :
      (∑ e, P.mass e * α e) + (∑ f, Q.mass f * β f) ≤ price c x := by
    obtain ⟨a,b,prices⟩ := exists_portPrices P Q d z hn α β
      (fun e f τ ht => (hd e f).trans (hm (e,f) τ ht))
    exact prices.bound hn hx c hc
  obtain ⟨r,hr,hcost⟩ := exists_coupling P.mass Q.mass cost (price c x) hnC dual
  exact ⟨r,σ,hr,hr.total P.unit,hs,hcost⟩

end ATSP.Path
