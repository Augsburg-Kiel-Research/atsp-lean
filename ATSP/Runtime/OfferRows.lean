/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Offer
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The row conditions and the actual local plan

Positive coordinates must use allowed incidences. This encodes the
implications in the definitions of a plan and a reservation by zero
upper bounds. The row conditions admit neither a relaxation nor a
choice of how to split the selected mass during reconstruction.
-/

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
@[expose] public section
namespace ATSP.Runtime.OfferLP
open Finset Local Scaled

/-- True for an arrival, false for a departure. -/
abbrev Col (V : Type) := Bool × Port V × G V

variable {V : Type} [DecidableEq V] [Fintype V] {cap : Port V → ℚ} {τ : ℚ}

def vector (p : Plan cap τ) : Col V → ℚ :=
  fun j => if j.1 then p.arrive j.2.1 j.2.2 else p.depart j.2.1 j.2.2

def portSum (u : Col V → ℚ) (b : Bool) (q : Port V) := ∑ g, u (b,q,g)

def gateSum (u : Col V → ℚ) (b : Bool) (g : G V) := ∑ q, u (b,q,g)

structure Bounds (l h a d : ℚ) : Prop where
  lower : l ≤ a
  upper : a ≤ h
  equal : a = d

namespace Input
variable {z : Input V} {u : Col V → ℚ}

def common (empty arrival : Bool) (q : Port V) : G V → Prop
  | .inl none => True
  | .inl (some true) => empty = true → arrival = false
  | .inl (some false) => False
  | .inr (s,t) => q = if arrival then s else t

instance (empty arrival : Bool) (q : Port V) (g : G V) :
    Decidable (common empty arrival q g) := by
  rcases g with (_|(_|_))|⟨s,t⟩ <;> unfold common <;> infer_instance

def allowed (z : Input V) (j : Col V) :=
  common z.empty j.1 j.2.1 j.2.2 ∧ z.mode.permit j.1 j.2.1 j.2.2

instance (z : Input V) (j : Col V) : Decidable (z.allowed j) := by
  unfold allowed
  infer_instance

def floor (z : Input V) (g : G V) := if g = core V then z.τ else 0

def invoice (z : Input V) (u : Col V → ℚ) :=
  (∑ q : Port V, ∑ g : G V, z.σ * u (true,q,g) * z.a.enter q.2.2.2 g) +
  (∑ q : Port V, ∑ g : G V, z.σ * u (false,q,g) * z.a.leave q.2.2.2 g) +
    ∑ g, z.a.central g * (z.σ * gateSum u true g)

structure Rows (z : Input V) (u : Col V → ℚ) : Prop where
  nn : ∀ j, 0 ≤ u j
  support : ∀ j, 0 < u j → z.allowed j
  ports : ∀ q, Bounds (z.mode.lower z.cap q) (z.mode.upper z.cap q)
      (portSum u true q) (portSum u false q)
  gates : ∀ g, Bounds (z.floor g) z.τ (gateSum u true g) (gateSum u false g)
  mass : z.mode.mass (portSum u true) = z.mode.target
  cost : z.invoice u ≤ z.budget

/-- Read the two families of coordinates without solving another flow problem. -/
def Rows.plan (h : z.Rows u) : Plan z.cap z.τ where
  arrive := fun q g => u (true,q,g)
  depart := fun q g => u (false,q,g)
  arrive_nn := fun _ _ => h.nn _
  depart_nn := fun _ _ => h.nn _
  space := fun q => (h.ports q).upper.trans (z.mode.upper_le z.cap q)
  ports := fun q => (h.ports q).equal
  gates := fun g => (h.gates g).equal
  limit := fun g => (h.gates g).upper
  compulsory := by
    refine le_antisymm (h.gates _).upper ?_
    have hl := (h.gates (core V)).lower
    rwa [floor,ite_eq_left rfl] at hl
  fixed_in := fun q s t pos => (h.support (true,q,.inr (s,t)) pos).1
  fixed_out := fun q s t pos => (h.support (false,q,.inr (s,t)) pos).1
  unused := by
    intro q
    constructor
    · exact le_antisymm (le_of_not_gt fun hp =>
        (h.support (true,q,.inl (some false)) hp).1) (h.nn _)
    · exact le_antisymm (le_of_not_gt fun hp =>
        (h.support (false,q,.inl (some false)) hp).1) (h.nn _)

theorem Rows.vector_eq (h : z.Rows u) : vector h.plan = u := by
  funext j
  rcases j with ⟨(_|_),q,g⟩ <;> rfl

theorem Rows.fits (h : z.Rows u) : z.Fits h.plan := by
  refine ⟨h.cost,(Mode.accepts_iff h.plan z.mode).mpr ?_,?_⟩
  · exact ⟨fun q g pos => (h.support (true,q,g) pos).2,
      fun q g pos => (h.support (false,q,g) pos).2,
      fun q => ⟨(h.ports q).lower,(h.ports q).upper⟩,h.mass⟩
  · intro he
    apply sum_eq_zero
    intro q _
    apply le_antisymm _ (h.plan.arrive_nn _ _)
    exact le_of_not_gt fun hp =>
      Bool.noConfusion ((h.support (true,q,swing V) hp).1 he)

theorem Fits.rows {p : Plan z.cap z.τ} (h : z.Fits p) : z.Rows (vector p) := by
  obtain ⟨ha,hd,lim,mass⟩ := (Mode.accepts_iff p z.mode).mp h.branch
  refine ⟨?_,?_,fun q => ⟨(lim q).1,(lim q).2,p.ports q⟩,?_,mass,h.cost⟩
  · rintro ⟨(_|_),q,g⟩
    · exact p.depart_nn _ _
    · exact p.arrive_nn _ _
  · rintro ⟨b,q,g⟩ hp
    constructor
    · change common z.empty b q g
      rcases g with (_|(_|_))|⟨s,t⟩
      · trivial
      · cases b
        · exact hp.ne (p.unused q).2.symm
        · exact hp.ne (p.unused q).1.symm
      · intro he
        cases b
        · rfl
        · have pos : 0 < p.load (swing V) :=
            hp.trans_le (single_le_sum (f := fun i => p.arrive i (swing V))
              (fun i _ => p.arrive_nn i _) (mem_univ q))
          exact False.elim (pos.ne' (h.vacant he))
      · cases b
        · exact p.fixed_out _ _ _ hp
        · exact p.fixed_in _ _ _ hp
    · cases b
      · exact hd q g hp
      · exact ha q g hp
  · intro g
    refine ⟨?_,p.limit _,p.gates _⟩
    unfold floor
    split
    · next eq =>
      subst g
      exact p.compulsory.ge
    · exact sum_nonneg fun _ _ => p.arrive_nn _ _

theorem rows_iff (z : Input V) (u : Col V → ℚ) :
    z.Rows u ↔ ∃ p, z.Fits p ∧ vector p = u := by
  constructor
  · exact fun h => ⟨h.plan,h.fits,h.vector_eq⟩
  · rintro ⟨p,h,rfl⟩
    exact h.rows

end Input
end ATSP.Runtime.OfferLP
