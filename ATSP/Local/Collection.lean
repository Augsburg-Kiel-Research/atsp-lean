/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Live
public import ATSP.Local.Wake
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Assembling compatible local plans on all original labels -/

@[expose] public section
namespace ATSP.Local
open Finset Prices Deletion Rank ATSP.Path Scaled

variable {V : Type*} [DecidableEq V] [Fintype V] {B S : Finset V}
    {x : Amount V} {Y : Shore B → ℚ} {n : ℕ} {f : Fin n → Node x Y}
    {π : V → ℚ} {c : DirectedMetric V}
    {F : Control f S} {i j : Fin n} {P : Finset ℚ} {σ τ C : ℚ} {r : Fin n → Line}

structure Settlement (H : Node x Y) (σ τ C : ℚ) where
  φ : Amount V
  split : ∀ e, 0 ≤ φ e ∧ φ e ≤ x e
  offer : Offer H φ σ τ C

structure Opened (F : Control f S) (i : Fin n) (P : Finset ℚ) (σ τ C : ℚ) where
  offer : Offer (f i) (F.lower i) σ τ C
  b : Bool
  high : ¬low F P i → offer.p.Only false true
  res : low F P i → Reservation offer.p b (F.d i)

theorem opened (h : Live F i P σ τ C) : Nonempty (Opened F i P σ τ C) := by
  obtain ⟨z,high,lo⟩ := h
  by_cases hl : low F P i
  · obtain ⟨b,hb⟩ := lo hl
    exact ⟨z,b,high,fun _ => hb⟩
  exact ⟨z,true,high,fun h => False.elim (hl h)⟩

namespace Opened
variable (z : Opened F i P σ τ C)

def piece : Settlement (f i) σ τ C :=
  ⟨F.lower i,fun e => ⟨(F.split (F.W i)).nonneg e,(F.split (F.W i)).le e⟩,z.offer⟩

def reserved (a : V × V) := z.offer.p.selected (z.b,true,a)

theorem bound (a : V × V) :
    z.reserved a ≤ x (if z.b then a else a.swap) := by
  refine (z.offer.p.space _).trans ?_
  let e := if z.b then a else a.swap
  change F.lower i e * enters (f i).zone a ≤ x e
  unfold enters
  split
  · rw [mul_one]
    exact (F.split (F.W i)).le e
  · rw [mul_zero]
    exact F.feasible.nonneg _

def respects {j : Fin n} {M : ℚ} (u : Settlement (f j) σ τ M) : Prop :=
  u.φ = 0 ∧ u.offer.p.Only z.b false ∧ ∀ a,
    u.offer.p.selected (z.b,false,a) ≤ x (if z.b then a else a.swap) - z.reserved a

theorem descendant (v : ValidPattern F P σ τ) (h : Shut F P i j)
    (u : Line) (hu : Oriented F j u) :
    ∃ t : Settlement (f j) σ τ (evalAt u P σ), z.respects t := by
  have hm : ∑ a, z.reserved a ≤ 1 - τ := by
    unfold reserved
    rw [(z.res h.2.1).mass]
    linarith only [(F.mass i).2,(v.active i h.2.1).1,v.half]
  obtain ⟨t,only,free⟩ := hu.stopped v h.sleep z.b z.reserved
    (fun a => sum_nonneg fun _ _ => z.offer.p.arrive_nn _ _) z.bound hm
  exact ⟨⟨0,fun _ => ⟨le_rfl,F.feasible.nonneg _⟩,t⟩,rfl,only,free⟩

end Opened

theorem collection (v : ValidPattern F P σ τ) (h : System 0 (arcCost c) x Y π)
    (hr : ∀ i, Oriented F i (r i)) :
    ∃ (D : Ledger x (fun i => (f i).zone) σ τ) (a : Fin n → Tariff V),
      Policy F D (low F P) ∧ (∀ i, (a i).Covers (D.p i) (f i)) ∧
        ∀ i, (a i).total (D.p i) σ ≤ evalAt (r i) P σ := by
  classical
  let z (i : Fin n) (ha : Awake F (low F P) i) :=
    Classical.choice (opened ((hr i).live v h ha))
  have select_one (j : Fin n) :
      ∃ u : Settlement (f j) σ τ (evalAt (r j) P σ),
        (∀ ha : Awake F (low F P) j, u = (z j ha).piece) ∧
        ∀ i, ∀ h : Shut F P i j, (z i h.1).respects u := by
    by_cases awake : Awake F (low F P) j
    · exact ⟨(z j awake).piece,fun _ => rfl,fun _ h => False.elim (h.sleep awake)⟩
    obtain ⟨i,hi⟩ := shut_exists awake
    obtain ⟨u,hu⟩ := (z i hi.1).descendant v hi (r j) (hr j)
    refine ⟨u,fun h => False.elim (awake h),fun k hk => ?_⟩
    obtain rfl := hi.unique hk
    exact hu
  choose u hu hv using select_one
  let D : Ledger x (fun i => (f i).zone) σ τ :=
    ⟨F.feasible,v.pos,v.unit,fun i => (u i).φ,fun i => (u i).split,fun i => (u i).offer.p,
      fun i => Scaled.paired (u i).offer.p⟩
  refine ⟨D,fun i => (u i).offer.a,?_,fun i => (u i).offer.covers,fun i => (u i).offer.cost⟩
  constructor
  · intro i ha
    change (u i).φ = _
    rw [hu i ha]
    rfl
  · intro i ha hi
    change (u i).offer.p.Only _ _
    rw [hu i ha]
    exact (z i ha).high hi
  · intro i ha hi
    refine ⟨(z i ha).b,?_,?_⟩
    · change Reservation (u i).offer.p _ _
      rw [hu i ha]
      exact (z i ha).res hi
    · intro j hj
      have hh := hv j i ⟨ha,hi,hj⟩
      refine ⟨hh.1,hh.2.1,?_⟩
      intro a
      change (u j).offer.p.selected _ ≤ _ - (u i).offer.p.selected _
      rw [hu i ha]
      exact hh.2.2 a

end ATSP.Local
