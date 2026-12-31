/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Activation
import Mathlib.Tactic.Linarith

/-! # Mean ordinary charge on the adjusted schedule

The bound distinguishes ordinary first nodes from proper descendants.
At scale two at a proper descendant both optional charges vanish.
-/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path ATSP.Certificate.Tour

variable {V : Type*} [DecidableEq V] [Fintype V] {B S T : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V} {L : ℚ}

theorem reverse_toll {a b : V} {l : List V} (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (ht : Block x Y S T) (hr : Route (rev x) T a b l) :
    ∃ r, Route x T b a r ∧ Network.charge (ATSP.Path.toll Y) b r =
      Network.charge (ATSP.Path.toll Y) a l := by
  obtain ⟨r,hp,_,eq⟩ := reverse_cost (localPrice Y S T 1) hr
  rw [restrict_fare ht h hp,restrict_fare (reverse_block ht) (reverse_system h hx) hr,
    div_one,div_one] at eq
  exact ⟨r,hp,eq⟩

theorem reverse_diameter {a b : V} (h : System 0 (arcCost c) x Y π)
    (hx : TourFeasible x) (ht : Block x Y S T) (diam : Diameter x Y T a b L) :
    Diameter (rev x) Y T b a L := by
  refine ⟨fun u hu v hv => ?_,fun l hl => ?_⟩
  · obtain ⟨l,hl,cost⟩ := diam.bounded v hv u hu
    obtain ⟨r,hr,eq⟩ := reverse_toll (reverse_system h hx) (rev_feasible hx) (reverse_block ht) hl
    exact ⟨r,hr,eq.trans_le cost⟩
  · obtain ⟨r,hr,eq⟩ := reverse_toll h hx ht hl
    exact (diam.attained r hr).trans_eq eq

variable (F : Control f S) (i : Fin n)

def Routine (p : Node x Y) (φ : Amount V) (a : Prop) : Prop :=
  p.Ordinary ∧ (a → ¬Needs x φ Y p.zone ∧ ¬Needs (rev x) (opposite x φ) Y p.zone)

theorem modest (h : System 0 (arcCost c) x Y π)
    (diam : Diameter x Y (f i).zone (f i).i (f i).j L)
    (ho : Routine (f i) (F.lower i) (Clear F i)) (hc : Clear F i)
    (o : Bool) (hl : 0 < L) (hd : 0 < input F i o) (he : exit F i o < 1/2)
    (s : Scales.Row) (row : Scale.rowFor (1/exit F i o) 2 Scales.rows = some s) :
    load s (input F i o) (exit F i o) ≤ 117/200 + 1/100000000 := by
  by_contra! large
  cases o
  · exact (ho.2 hc).1 ⟨⟨_,(f i).route.start,_,(f i).route.stop,L,diam,hl⟩,
      hd,he,s,row,large⟩
  · exact (ho.2 hc).2 ⟨⟨_,(f i).route.stop,_,(f i).route.start,L,
      reverse_diameter h F.feasible (f i).block diam,hl⟩,hd,he,s,row,large⟩

theorem usual_mean (D : Scale.Distribution (Scale.cuts (thresholds F)) Scales.rows)
    (h : System 0 (arcCost c) x Y π) (stable : Stable F)
    (diam : Diameter x Y (f i).zone (f i).i (f i).j L)
    (ho : Routine (f i) (F.lower i) (Clear F i)) :
    Scale.expectation D.law (Scale.value (lift (ordinaryLines F i L)) (thresholds F)) ≤
      (Scale.allowance + Scale.eps) * (f i).A := by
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
  · refine (D.ordinary nn ha' hw' g init ?_).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by unfold Scale.eps; norm_num)) nn)
    intro σ hs _
    rcases one_high F i with hf|hr
    · exact .inl ⟨(high _ σ hs hf).le,cap _ σ hs⟩
    · exact .inr ⟨(high _ σ hs hr).le,cap _ σ hs⟩
  push Not at init
  obtain ⟨o,lt⟩ := init
  have bad := fun stop => lt.not_ge (base o 2 le_rfl stop).le
  have hc : Clear F i := by
    by_contra h'
    exact bad ((stopped F i stable h' o).imp_right Or.inl)
  have hl := hn.lt_of_ne (fun eq => bad (.inr (.inr (.inr eq.symm))))
  have hd := (counts F i o).1.lt_of_ne (fun eq => bad (.inr (.inr (.inl eq.symm))))
  have he : exit F i o < 1/2 := lt_of_not_ge (fun ge => bad (.inr (.inl ge)))
  refine small_mean D hl ha hw hd (counts F i o).2 he (cut F i o)
    (modest F i h diam ho hc o hl hd he) g ?_
  intro σ hs _
  have fee := ordinary_value F i L σ o
  rw [clear_enabled F i hc σ hs] at fee
  change g σ o = _ at fee
  cases o
  · rw [fee,high _ σ hs ((one_high F i).resolve_left he.not_ge)]
  · rw [fee,high _ σ hs ((one_high F i).resolve_right he.not_ge),add_comm]

end ATSP.Local
