/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Path.GateSchedule
public import ATSP.Path.ShortEndpoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regular nodes under the short scale law -/

@[expose] public section
namespace ATSP.Path.Short
open Finset ATSP.Local Rank

open Prices Deletion

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V} {L : ℚ}

theorem light {Q : Finset ℚ} (D : ShortLaw (Scale.cuts Q)) {A L W d e : ℚ}
    (hl : 0 < L) (ha : L ≤ A) (hw : W ≤ A)
    (hd : 0 < d) (he : d ≤ e) (cut : 1/e ∈ Q) (small : d ≤ 27/100)
    (f : Scale.Charge)
    (cost : ∀ σ, 2 ≤ σ → σ < 3 → f σ false + f σ true =
      Local.fee W L d e Q σ true + (W + 2*(L:ℝ))) :
    Scale.expectation D.law f ≤ 3807/1000 * A := by
  have law : Scale.Block D.law 2 limit := D.dist.inside.prepend limit_gt (by norm_num)
  rw [← mul_one (3807/1000 * (A:ℝ)),← D.total,← Scale.avg_const]
  apply law.avg_mono
  intro σ lo hi
  have hp : 0 ≤ (L:ℝ) := by exact_mod_cast hl.le
  have le : (L:ℝ) ≤ A := by exact_mod_cast ha
  have wa : (W:ℝ) ≤ A := by exact_mod_cast hw
  have hd' : (d:ℝ) ≤ 27/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr small
  have max : σ*d ≤ 807/1000 := by
    linarith only [mul_le_mul_of_nonneg_left hd' (by linarith : 0 ≤ σ),hi,limit_bound]
  rw [cost σ lo (hi.trans limit_lt),fee_eq hd.le he cut]
  split <;> linarith only [le,wa,hp,mul_le_mul_of_nonneg_right max hp]

variable (F : Control f S) (i : Fin n)

def Routine (p : Node x Y) (φ : Amount V) (a : Prop) : Prop :=
  p.Ordinary ∧ (a → ¬Needs x φ Y p.zone ∧ ¬Needs (rev x) (opposite x φ) Y p.zone)

theorem modest (h : System 0 (arcCost c) x Y π)
    (diam : Diameter x Y (f i).zone (f i).i (f i).j L)
    (ho : Routine (f i) (F.lower i) (Clear F i)) (hc : Clear F i)
    (o : Bool) (hl : 0 < L) (he : exit F i o < 1/2) : input F i o ≤ 27/100 := by
  by_contra! large
  cases o
  · exact (ho.2 hc).1 ⟨⟨_,(f i).route.start,_,(f i).route.stop,L,diam,hl⟩,
      large,he⟩
  · exact (ho.2 hc).2 ⟨⟨_,(f i).route.stop,_,(f i).route.start,L,
      reverse_diameter h F.feasible (f i).block diam,hl⟩,large,he⟩

theorem usual_mean (D : ShortLaw (Scale.cuts (thresholds F)))
    (h : System 0 (arcCost c) x Y π) (stable : Stable F)
    (diam : Diameter x Y (f i).zone (f i).i (f i).j L)
    (ho : Routine (f i) (F.lower i) (Clear F i)) :
    Scale.expectation D.law (Scale.value (lift (ordinaryLines F i L)) (thresholds F)) ≤
      3807/1000 * (f i).A := by
  obtain ⟨l,_,le⟩ := diam.bounded _ (f i).route.start _ (f i).route.stop
  have hn := (charge_nonneg (toll_nonneg h.nonneg) _ l).trans le
  have hw := ho.1.tollBound
  have ha := (diam.attained _ (f i).route).trans hw
  have nn : (0:ℝ) ≤ (f i).A := by exact_mod_cast hn.trans ha
  have ha' : (L:ℝ) ≤ (f i).A := by exact_mod_cast ha
  have hw' : ((f i).W:ℝ) ≤ (f i).A := by exact_mod_cast hw
  let g := Scale.value (lift (ordinaryLines F i L)) (thresholds F)
  have base (o : Bool) (σ : ℝ) (hs : 2 ≤ σ)
      (stop : enabled F i (Scale.pattern (thresholds F) σ) o = false ∨
        1/2 ≤ exit F i o ∨ input F i o = 0 ∨ L = 0) :
      g σ o = (f i).W + 2*(L:ℝ) :=
    fee_base (counts F i o).1 (counts F i o).2 (cut F i o) hs stop
  have high (o : Bool) (σ : ℝ) (hs : 2 ≤ σ) (he : 1/2 ≤ exit F i o) :
      g σ o = (f i).W + 2*(L:ℝ) := base o σ hs (.inr (.inl he))
  have cap (o : Bool) (σ : ℝ) (hs : 2 ≤ σ) :
      g σ o ≤ (f i).W + 4*(L:ℝ) :=
    fee_cap hn (counts F i o).1 (counts F i o).2 (cut F i o) hs
  by_cases init : ∀ o, g 2 o ≤ (f i).W + 2*(L:ℝ)
  · refine (D.descendant (A := (f i).A) g ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (by norm_num) nn)
    · linarith only [init false,init true,ha',hw']
    intro σ hs _
    rcases one_high F i with hf|hr
    · linarith only [high _ σ hs hf,cap true σ hs,ha',hw']
    · linarith only [high _ σ hs hr,cap false σ hs,ha',hw']
  push Not at init
  obtain ⟨o,lt⟩ := init
  have bad := fun stop => lt.not_ge (base o 2 le_rfl stop).le
  have hc : Clear F i := by
    by_contra h'
    exact bad ((stopped F i stable h' o).imp_right Or.inl)
  have hl := hn.lt_of_ne (fun eq => bad (.inr (.inr (.inr eq.symm))))
  have hd := (counts F i o).1.lt_of_ne (fun eq => bad (.inr (.inr (.inl eq.symm))))
  have he : exit F i o < 1/2 := lt_of_not_ge (fun ge => bad (.inr (.inl ge)))
  refine light D hl ha hw hd (counts F i o).2 (cut F i o)
    (modest F i h diam ho hc o hl he) g ?_
  intro σ hs _
  have fee := ordinary_value F i L σ o
  rw [clear_enabled F i hc σ hs] at fee
  change g σ o = _ at fee
  cases o
  · rw [fee,high _ σ hs ((one_high F i).resolve_left he.not_ge)]
  · rw [fee,high _ σ hs ((one_high F i).resolve_right he.not_ge),add_comm]

end ATSP.Path.Short
