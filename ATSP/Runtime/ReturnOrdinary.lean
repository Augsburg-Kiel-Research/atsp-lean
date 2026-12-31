/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Diameter
public import ATSP.Local.Selection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The scale-two trial with ordinary local walks

At most one of the two directions of a node can be low. At scale
two the ordinary tariffs therefore have combined cost at most eight
times the node's newly covered price.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
@[expose] public section
namespace ATSP.Runtime.Return
open Finset ATSP.Path Prices Network Deletion ATSP.Local

variable {V : Type} [DecidableEq V] [Fintype V] {x : Amount V}
    {B S : Finset V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {vs : List V} {edge : V → V → ℚ}

def radius (vs : List V) (edge : V → V → ℚ) (u : Node x Y) :=
  Paths.dist vs x u.zone edge (u.i,u.j)

theorem radius_spec (full : ∀ i, i ∈ vs) (he : edge = toll Y) (hn : ∀ A, 0 ≤ Y A)
    {u : Node x Y} (h : u.Ordinary) :
    Diameter x Y u.zone u.i u.j (radius vs edge u) := by
  subst edge
  obtain ⟨L,hd⟩ := h.farthest
  obtain ⟨⟨m,hm,eq⟩,le⟩ := Paths.dist_spec full hn u.block.strong u.route.start u.route.stop
  obtain ⟨l,hl,cost⟩ := hd.bounded _ u.route.start _ u.route.stop
  have e : radius vs (toll Y) u = L := le_antisymm ((le l hl).trans cost)
    ((hd.attained _ hm).trans_eq eq)
  rw [e]
  exact hd

def ordinaryRates (vs : List V) (edge : V → V → ℚ) (F : Control f S) (i : Fin n) : Lines :=
  fun Q o => usual (Network.charge edge (f i).i (f i).l) (radius vs edge (f i))
    (input F i o) (exit F i o) Q (enabled F i Q o)

theorem ordinaryRates_eq (vs : List V) (he : edge = toll Y) (F : Control f S) (i : Fin n) :
    ordinaryRates vs edge F i = ordinaryLines F i (radius vs edge (f i)) := by
  subst edge
  rfl

theorem ordinary_pair (F : Control f S) (i : Fin n) (hn : ∀ A, 0 ≤ Y A)
    (ho : (f i).Ordinary) {L : ℚ} (hd : Diameter x Y (f i).zone (f i).i (f i).j L) :
    evaluate (ordinaryLines F i L) (thresholds F) (2,false) false +
    evaluate (ordinaryLines F i L) (thresholds F) (2,false) true ≤ 8 * (f i).A := by
  obtain ⟨l,_,le⟩ := hd.bounded _ (f i).route.start _ (f i).route.stop
  have hl := (charge_nonneg (toll_nonneg hn) _ l).trans le
  have hw := ho.tollBound
  have ha := (hd.attained _ (f i).route).trans hw
  let val (o) := evaluate (ordinaryLines F i L) (thresholds F) (2,false) o
  have bound (o : Bool) : val o ≤ (f i).W + 4*L ∧
      (1/2 ≤ exit F i o → val o = (f i).W + 2*L) := by
    simp only [val,evaluate,ordinaryLines,usual]
    split
    · next active =>
      obtain ⟨hi,he⟩ := counts F i o
      have low : 2 * exit F i o < 1 := by
        rcases active.2 with hz|pos
        · rw [hz,mul_zero]; exact zero_lt_one
        have hp : 0 < exit F i o := (hi.trans he).lt_of_ne (by
          intro h
          have hp := (mem_filter.mp pos).2
          simp [← h] at hp
          linarith only [hp])
        exact ((Scale.low_rule hp (cut F i o) (2,false)).mp pos).resolve_right (by simp)
      have cap : 2 * input F i o ≤ 1 := by linarith only [low,he]
      exact ⟨by linarith only [mul_le_mul_of_nonneg_right cap hl],fun high =>
        False.elim (by linarith only [low,high])⟩
    · rw [mul_zero,add_zero]
      exact ⟨by linarith only [hl],fun _ => rfl⟩
  rcases one_high F i with a|a
  · exact (add_le_add ((bound _).2 a).le (bound _).1).trans (by linarith only [ha,hw])
  · exact (add_le_add (bound _).1 ((bound _).2 a).le).trans (by linarith only [ha,hw])

theorem double_rates (full : ∀ i, i ∈ vs) (he : edge = toll Y) (hn : ∀ A, 0 ≤ Y A)
    (F : Control f S) (ho : ∀ i, (f i).Ordinary) :
    (∀ i, GenericPriced F i (ordinaryRates vs edge F i)) ∧
    ∃ o, (∑ i, evaluate (ordinaryRates vs edge F i) (thresholds F) (2,false) o) ≤
      4 * ((∑ A, Y A) - paid Y S) := by
  have hd := fun i => radius_spec full he hn (ho i)
  simp only [ordinaryRates_eq vs he]
  refine ⟨fun i => .regular _ (hd i),?_⟩
  have hh := sum_le_sum (s := univ) (fun i _ => ordinary_pair F i hn (ho i) (hd i))
  rw [sum_add_distrib,← mul_sum,F.schedule.identity] at hh
  by_contra! h
  linarith only [hh,h false,h true]

end ATSP.Runtime.Return
