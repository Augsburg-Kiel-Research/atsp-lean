/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.GateSearch
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # The LP calls at awake and stopped nodes

The first LP at a low node also chooses the reservation side. All
descendants use the remaining capacity on exactly this side.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.Gate
open Finset Prices Deletion Rank ATSP.Path Scaled Local

variable {V : Type} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {σ τ L W U : ℚ} {H : Node x Y}
    {edge : V → V → ℚ} {vs : List V} {C : ℚ} {z : Data V}

open OfferLP

variable {S : Finset V} {n : ℕ} {f : Fin n → Node x Y} {F : Control f S}
    {i j : Fin n} {P : Finset ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {r : Fin n → Line}

structure ActivePlan (F : Control f S) (i : Fin n) (P : Finset ℚ) (σ τ C : ℚ) where
  p : Plan (capacity x (F.lower i) (f i).zone) τ
  a : Tariff V
  covers : a.Covers p (f i)
  cost : a.total p σ ≤ C
  b : Bool
  high : ¬ low F P i → p.Only false true
  res : low F P i → Reservation p b (F.d i)

def active (o : Oracle V) (hz : Valid (f i) z) (v : ValidPattern F P σ τ)
    (live : Live F i P σ τ C) : ActivePlan F i P σ τ C := by
  letI : Decidable (low F P i) := inferInstanceAs (Decidable (lowAt (F.e i) P))
  if hl : low F P i then
    let m (j : Bool × Bool) : Mode V := .low j.1 (F.d i) j.2
    have hex : ∃ j ∈ sides, ∃ u : Offer (f i) (F.lower i) σ τ C, (m j).Accepts u.p := by
      obtain ⟨u,_,h⟩ := live
      obtain ⟨b,hb⟩ := h hl
      obtain ⟨a,ha⟩ := (Mode.reservation_iff u.p).mp hb
      exact ⟨(b,a),in_sides _ _,u,ha⟩
    let q := quote o hz v.pos.le sides m hex
    exact ⟨q.p,q.a,q.covers,q.cost,q.i.1,fun h => False.elim (h hl),fun _ => q.branch.1⟩
  else
    let m (_ : Unit) : Mode V := .high false
    have hex : ∃ j ∈ [()], ∃ u : Offer (f i) (F.lower i) σ τ C, (m j).Accepts u.p := by
      obtain ⟨u,h,_⟩ := live
      exact ⟨(),by simp,u,h hl⟩
    let q := quote o hz v.pos.le [()] m hex
    exact ⟨q.p,q.a,q.covers,q.cost,true,fun _ => q.branch,fun h => False.elim (hl h)⟩

structure Site (H : Node x Y) (σ τ C : ℚ) where
  φ : Amount V
  split : ∀ a, 0 ≤ φ a ∧ φ a ≤ x a
  p : Plan (capacity x φ H.zone) τ
  a : Tariff V
  covers : a.Covers p H
  cost : a.total p σ ≤ C

namespace ActivePlan
variable (u : ActivePlan F i P σ τ C)

def site : Site (f i) σ τ C :=
  ⟨F.lower i,fun e => ⟨(F.split (F.W i)).nonneg e,(F.split (F.W i)).le e⟩,
    u.p,u.a,u.covers,u.cost⟩

def reserved (a : V × V) := u.p.selected (u.b,true,a)

theorem bound (a : V × V) :
    u.reserved a ≤ x (if u.b then a else a.swap) := by
  refine (u.p.space _).trans ?_
  let e := if u.b then a else a.swap
  change F.lower i e * enters (f i).zone a ≤ x e
  unfold enters
  split
  · rw [mul_one]
    exact (F.split (F.W i)).le e
  · rw [mul_zero]
    exact F.feasible.nonneg _

def respects {M : ℚ} (t : Site (f j) σ τ M) : Prop :=
  t.φ = 0 ∧ t.p.Only u.b false ∧ ∀ a,
    t.p.selected (u.b,false,a) ≤ x (if u.b then a else a.swap) - u.reserved a

def upper (T : Finset V) (q : Port V) :=
  if q.1 = u.b ∧ q.2.1 = false then
    x (if u.b then q.2.2 else q.2.2.swap) - u.reserved q.2.2
  else capacity x 0 T q


def stopped (o : Oracle V) (hz : Valid (f j) z) (v : ValidPattern F P σ τ)
    (h : Shut F P i j) {s : Line} (hr : Oriented F j s) :
    {t : Site (f j) σ τ (evalAt s P σ) // u.respects t} := by
  let m (_ : Unit) : Mode V := .stopped u.b (u.upper (f j).zone)
  have hex : ∃ k ∈ [()], ∃ t : Offer (f j) 0 σ τ (evalAt s P σ), (m k).Accepts t.p := by
    have hm : ∑ a, u.reserved a ≤ 1 - τ := by
      unfold reserved
      rw [(u.res h.2.1).mass]
      linarith only [(F.mass i).2,(v.active i h.2.1).1,v.half]
    obtain ⟨t,only,free⟩ := hr.stopped v h.sleep u.b u.reserved
      (fun a => sum_nonneg fun _ _ => u.p.arrive_nn _ _) u.bound hm
    refine ⟨(),by simp,t,only,fun q => ?_⟩
    rw [upper]
    split
    next ht =>
      rcases q with ⟨b,l,a⟩
      change b = u.b ∧ l = false at ht
      obtain ⟨rfl,rfl⟩ := ht
      exact free a
    next => exact t.p.space _
  let q := quote o hz v.pos.le [()] m hex
  refine ⟨⟨0,fun _ => ⟨le_rfl,F.feasible.nonneg _⟩,q.p,q.a,q.covers,q.cost⟩,rfl,q.branch.1,fun a => ?_⟩
  have he : q.p.selected (u.b,false,a) ≤ u.upper (f j).zone (u.b,false,a) :=
    q.branch.2 (u.b,false,a)
  simpa only [upper,true_and,↓reduceIte] using he

end ActivePlan
end ATSP.Runtime.Gate
