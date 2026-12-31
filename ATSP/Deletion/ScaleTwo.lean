/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Schedule
public import ATSP.Network.Realization
public import ATSP.Network.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The common scale-two estimate, from plans to a tour

The network construction must supply two feasible plans and justify the
local charges. The comparison below is on their fractional objectives.
Rounding is needed for only one orientation. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Path Network

/-- Each compulsory arm is bounded by the diameter. When present the
two optional passages cost at most twice their scaled mass times L. -/
def cap (W L d e : ℚ) : ℚ :=
  W + 2 * L + if e < 1 / 2 then 4 * d * L else 0

theorem cap_pair {W L A d e d' e' : ℚ}
    (hn : 0 ≤ L) (hl : L ≤ W) (hw : W ≤ A)
    (hd : d ≤ e) (hd' : d' ≤ e') (he : 1 ≤ e + e') :
    cap W L d e + cap W L d' e' ≤ 8 * A := by
  unfold cap
  split_ifs with h h' h'
  · linarith
  · have := mul_le_mul_of_nonneg_right (hd.trans h.le) hn
    linarith
  · have := mul_le_mul_of_nonneg_right (hd'.trans h'.le) hn
    linarith
  · linarith

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y}

structure BoundaryMass where
  d : ℚ
  e : ℚ
  revD : ℚ
  revE : ℚ
  forward : d ≤ e
  backward : revD ≤ revE
  both : 1 ≤ e + revE

def boundaryMass {U : Type*} [Fintype U] [DecidableEq U]
    {rank : U → ℕ} {N T : Finset U} {u φ : Amount U}
    (h : Rank.Split rank N u φ) (hu : TourFeasible u) (ht : T ⊆ N)
    (hne : T.Nonempty) (hp : T ≠ univ) : BoundaryMass where
  d := incoming φ T
  e := outgoing φ T
  revD := incoming (Rank.rev (u - φ)) T
  revE := outgoing (Rank.rev (u - φ)) T
  forward := h.input_le_exit ht
  backward := (h.reversed hu).input_le_exit ht
  both := h.exit_sum hu ht hne hp

/-- At each node the same diameter and middle walk are used twice. -/
structure Twin (c : DirectedMetric V) {n : ℕ} (f : Fin n → Node x Y) (P : ℚ) where
  first : Plan V c
  second : Plan V c
  L : Fin n → ℚ
  mass : Fin n → BoundaryMass
  diameter : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i)
  left : first.price ≤ 2 * P + ∑ i, cap (f i).W (L i) (mass i).d (mass i).e
  right : second.price ≤ 2 * P + ∑ i, cap (f i).W (L i) (mass i).revD (mass i).revE

theorem Twin.select (t : Twin c f (∑ R, Y R)) (h : Schedule x Y S f)
    (hy : ∀ R, 0 ≤ Y R) (ho : ∀ i, (f i).Ordinary) :
    ∃ p : Plan V c, p.price ≤ 6 * ∑ R, Y R - 4 * paid Y S := by
  have pair (i : Fin n) :
      cap (f i).W (t.L i) (t.mass i).d (t.mass i).e +
        cap (f i).W (t.L i) (t.mass i).revD (t.mass i).revE ≤ 8 * (f i).A := by
    have H := t.diameter i
    obtain ⟨l,_,hl⟩ := H.bounded _ (f i).route.start _ (f i).route.stop
    exact cap_pair ((charge_nonneg (toll_nonneg hy) _ l).trans hl)
      (H.attained _ (f i).route) (ho i).tollBound
      (t.mass i).forward (t.mass i).backward (t.mass i).both
  have sum := sum_le_sum (s := univ) fun i _ => pair i
  rw [sum_add_distrib,← mul_sum,h.identity] at sum
  have bound := add_le_add t.left t.right
  rcases le_total t.first.price t.second.price with hl | hl
  · exact ⟨t.first,by linarith only [bound,sum,hl]⟩
  · exact ⟨t.second,by linarith only [bound,sum,hl]⟩

/-- Remaining construction obligation for Proposition 1. The proof may
pick the order of the deletions and any permitted interval walks. -/
def AtTwo (c : DirectedMetric V) (r : V) : Prop :=
  ∀ (x : Amount V) (Y : Prices.Shore {r} → ℚ) (π : V → ℚ),
    TourFeasible x → Prices.System 0 (Prices.arcCost c) x Y π →
    ∃ (n : ℕ) (f : Fin n → Node x Y), Schedule x Y {r} f ∧ (∀ i, (f i).Ordinary) ∧
      Nonempty (Twin c f (∑ R, Y R))

theorem six (r : V) (build : AtTwo c r) : ∃ xs, Cover.Guarantee c r xs 6 := by
  obtain ⟨x,hx,opt,Y,π,hs,eq⟩ := Prices.tour c r
  obtain ⟨n,f,hf,ho,⟨t⟩⟩ := build x Y π hx hs
  obtain ⟨p,hp⟩ := t.select hf hs.nonneg ho
  obtain ⟨xs,ham,cost⟩ := p.tour r
  have hz : paid Y {r} = 0 := sum_eq_zero fun R _ => ite_eq_left R.property.2
  rw [eq,hz] at hp
  exact ⟨xs,ham,fun u hu => by linarith only [cost,hp,opt u hu]⟩

end ATSP.Deletion
