/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Reservation
public import ATSP.Scaled.Tariff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The finite branches for a local tariff

At a low node the side reserved for descendants and the direction
witnessing the compulsory boundary are separate choices. The two
boundary branches cover the disjunction in a reservation. The high
branch takes the lower tails in the deletion policy.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.OfferLP
open Finset Local Scaled

inductive Mode (V : Type) where
  | high (head : Bool)
  | low (b : Bool) (d : ℚ) (front : Bool)
  | stopped (b : Bool) (upper : Port V → ℚ)

structure Input (V : Type) where
  cap : Port V → ℚ
  τ : ℚ
  a : Tariff V
  σ : ℚ
  budget : ℚ
  mode : Mode V
  empty : Bool

variable {V : Type} [DecidableEq V] [Fintype V] {cap : Port V → ℚ} {τ d : ℚ}
    {b front : Bool} (p : Plan cap τ)

def Boundary (p : Plan cap τ) (front : Bool) : Prop :=
  if front then ∀ q, 0 < p.arrive q (core V) → q.1 = true
  else ∀ q, 0 < p.depart q (core V) → q.1 = false

namespace Mode

def Accepts (m : Mode V) (p : Plan cap τ) : Prop :=
  match m with
  | .high h => p.Only h true
  | .low b d front => Reservation p b d ∧ Boundary p front
  | .stopped b upper => p.Only b false ∧ ∀ q, p.selected q ≤ upper q

omit [DecidableEq V] in
theorem reservation_iff :
    Reservation p b d ↔ ∃ front, (Mode.low b d front).Accepts p := by
  constructor
  · intro h
    rcases h.boundary with h'|h'
    · exact ⟨true,h,h'⟩
    · exact ⟨false,h,h'⟩
  · rintro ⟨front,h,_⟩
    exact h

def target : Mode V → ℚ
  | .low _ d _ => d
  | _ => 0

def mass (m : Mode V) (u : Port V → ℚ) : ℚ :=
  match m with
  | .low b _ _ => ∑ a, u (b,true,a)
  | _ => 0

def lower (m : Mode V) (cap : Port V → ℚ) (q : Port V) : ℚ :=
  match m with
  | .low .. => if q.1 = true ∧ q.2.1 = true then cap q else 0
  | _ => 0

def upper (m : Mode V) (cap : Port V → ℚ) (q : Port V) : ℚ :=
  match m with
  | .stopped _ u => min (cap q) (u q)
  | _ => cap q

def permit (m : Mode V) (arrival : Bool) (q : Port V) (g : G V) : Prop :=
  match m with
  | .high h => arrival = true → g = core V ∧ q.1 = h ∧ q.2.1 = true
  | .stopped b _ => arrival = true → g = core V ∧ q.1 = b ∧ q.2.1 = false
  | .low b _ front =>
    (q.1 = b → q.2.1 = false → g = core V) ∧
    (front = arrival → g = core V → q.1 = arrival) ∧
    (if arrival then ((q.1 = true ∧ q.2.1 = true) ↔ exterior g)
      else exterior g → q.1 = false ∧ q.2.1 = true)

def outside (g : G V) : Decidable (exterior g) := by
  rcases g with a|⟨q,r⟩ <;> unfold exterior <;> infer_instance

instance (m : Mode V) (arrival : Bool) (q : Port V) (g : G V) :
    Decidable (m.permit arrival q g) := by
  letI := outside g
  cases m <;> cases arrival <;> simp only [permit,ite_true,Bool.false_eq_true,ite_false] <;>
    infer_instance

omit [DecidableEq V] [Fintype V] in
theorem upper_le (m : Mode V) (cap : Port V → ℚ) (q : Port V) : m.upper cap q ≤ cap q := by
  cases m
  · exact le_rfl
  · exact le_rfl
  · exact min_le_left _ _

omit [DecidableEq V] in
theorem selection_nn (q : Port V) : 0 ≤ p.selected q :=
  sum_nonneg fun _ _ => p.arrive_nn _ _

omit [DecidableEq V] in
theorem active (q : Port V) (g : G V) (h : 0 < p.arrive q g) : 0 < p.selected q :=
  h.trans_le (single_le_sum (f := p.arrive q) (fun u _ => p.arrive_nn q u) (mem_univ g))

omit [DecidableEq V] in
theorem only_iff (h l : Bool) :
    p.Only h l ↔ ∀ q g, 0 < p.arrive q g → g = core V ∧ q.1 = h ∧ q.2.1 = l := by
  constructor
  · exact fun a q g pos => ⟨a.gate q g pos,a.side _ (active p _ _ pos)⟩
  · intro a
    refine ⟨fun q g pos => (a q g pos).1,fun q pos => ?_⟩
    by_contra hn
    exact pos.not_ge (sum_nonpos fun g _ => le_of_not_gt fun hg => hn (a q g hg).2)

def Conditions (m : Mode V) (p : Plan cap τ) : Prop :=
  (∀ q g, 0 < p.arrive q g → m.permit true q g) ∧
  (∀ q g, 0 < p.depart q g → m.permit false q g) ∧
  (∀ q, m.lower cap q ≤ p.selected q ∧ p.selected q ≤ m.upper cap q) ∧
  m.mass p.selected = m.target

omit [DecidableEq V] in
theorem low_iff :
    (Mode.low b d front).Accepts p ↔ (Mode.low b d front).Conditions p := by
  constructor
  · rintro ⟨h,hf⟩
    refine ⟨?_,?_,?_,h.mass⟩
    · intro q g pos
      refine ⟨?_,?_,?_⟩
      · rcases q with ⟨s,t,a⟩
        intro hs ht
        change s = b at hs
        change t = false at ht
        subst s t
        exact h.enter _ _ pos
      · rintro rfl rfl
        exact hf q pos
      · change (q.1 = true ∧ q.2.1 = true) ↔ exterior g
        refine ⟨?_,fun ext => h.from_head q g ext pos⟩
        rcases q with ⟨s,t,a⟩
        rintro ⟨hs,ht⟩
        change s = true at hs
        change t = true at ht
        subst s t
        exact h.outside _ _ pos
    · intro q g pos
      refine ⟨?_,?_,(fun he => h.to_tail q g he pos)⟩
      · rcases q with ⟨s,t,a⟩
        intro hs ht
        change s = b at hs
        change t = false at ht
        subst s t
        exact h.leave _ _ pos
      · rintro rfl rfl
        exact hf q pos
    · intro q
      refine ⟨?_,p.space q⟩
      rcases q with ⟨s,t,a⟩
      cases s <;> cases t
      · exact selection_nn p _
      · exact selection_nn p _
      · exact selection_nn p _
      · exact (h.all_in a).ge
  · rintro ⟨hin,hout,lim,mass⟩
    have bd : Boundary p front := by
      cases front
      · exact fun q pos => (hout q _ pos).2.1 rfl rfl
      · exact fun q pos => (hin q _ pos).2.1 rfl rfl
    refine ⟨⟨⟨fun a => le_antisymm (p.space _) (lim (true,true,a)).1,?_,?_,?_⟩,
      ?_,mass,fun _ g pos => (hin _ g pos).1 rfl rfl,
      fun _ g pos => (hout _ g pos).1 rfl rfl⟩,bd⟩
    · exact fun a g pos => ((hin (true,true,a) g pos).2.2).mp ⟨rfl,rfl⟩
    · exact fun q g ext pos => ((hin q g pos).2.2).mpr ext
    · exact fun q g ext pos => (hout q g pos).2.2 ext
    · cases front
      · exact .inr bd
      · exact .inl bd

omit [DecidableEq V] in
theorem accepts_iff (m : Mode V) : m.Accepts p ↔ m.Conditions p := by
  cases m with
  | low => exact low_iff p
  | high h =>
    rw [Accepts,only_iff]
    exact ⟨fun ok => ⟨fun q g pos _ => ok q g pos,fun _ _ _ e => False.elim (Bool.noConfusion e),
      fun q => ⟨selection_nn p q,p.space q⟩,rfl⟩,fun ok q g pos => ok.1 q g pos rfl⟩
  | stopped b u =>
    rw [Accepts,only_iff]
    exact ⟨fun ok => ⟨fun q g pos _ => ok.1 q g pos,fun _ _ _ e => False.elim (Bool.noConfusion e),
      fun q => ⟨selection_nn p q,le_min (p.space q) (ok.2 q)⟩,rfl⟩,
      fun ok => ⟨fun q g pos => ok.1 q g pos rfl,fun q =>
        (ok.2.2.1 q).2.trans (min_le_right _ _)⟩⟩

end Mode

structure Input.Fits (z : Input V) (p : Plan z.cap z.τ) : Prop where
  cost : z.a.total p z.σ ≤ z.budget
  branch : z.mode.Accepts p
  vacant : z.empty = true → p.load (swing V) = 0

end ATSP.Runtime.OfferLP
