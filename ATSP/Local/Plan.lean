/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option

/-! # Local fractional selections before scaling

Both inputs and outputs use the interior endpoint as their second
vertex. The first flag is true at a head. The second is true on a lower
portion. Fixed transitions have their own gate for each ordered pair.
-/

@[expose] public section
namespace ATSP.Local

abbrev Port (V : Type*) := Bool × Bool × V × V
abbrev G (V : Type*) := Option Bool ⊕ (Port V × Port V)

variable {V : Type*} [Fintype V]

structure Plan (cap : Port V → ℚ) (τ : ℚ) where
  arrive : Port V → G V → ℚ
  depart : Port V → G V → ℚ
  arrive_nn : ∀ p g, 0 ≤ arrive p g
  depart_nn : ∀ p g, 0 ≤ depart p g
  space : ∀ p, ∑ g, arrive p g ≤ cap p
  ports : ∀ p, ∑ g, arrive p g = ∑ g, depart p g
  gates : ∀ g, ∑ p, arrive p g = ∑ p, depart p g
  limit : ∀ g, ∑ p, arrive p g ≤ τ
  compulsory : ∑ p, arrive p (.inl none) = τ
  fixed_in : ∀ p q r, 0 < arrive p (.inr (q,r)) → p = q
  fixed_out : ∀ p q r, 0 < depart p (.inr (q,r)) → p = r
  unused : ∀ p, arrive p (.inl (some false)) = 0 ∧ depart p (.inl (some false)) = 0

def exterior {V : Type*} : G V → Prop
  | .inl b => b = some true
  | .inr (p,_) => p.1 = true ∧ p.2.1 = true

namespace Plan

variable {cap : Port V → ℚ} {τ : ℚ} (p : Plan cap τ)

def selected (q : Port V) := ∑ g, p.arrive q g
def load (g : G V) := ∑ q, p.arrive q g

structure Low : Prop where
  all_in : ∀ a, p.selected (true,true,a) = cap (true,true,a)
  outside : ∀ a g, 0 < p.arrive (true,true,a) g → exterior g
  from_head : ∀ q g, exterior g → 0 < p.arrive q g → q.1 = true ∧ q.2.1 = true
  to_tail : ∀ q g, exterior g → 0 < p.depart q g → q.1 = false ∧ q.2.1 = true

structure Only (head lower : Bool) : Prop where
  gate : ∀ q g, 0 < p.arrive q g → g = .inl none
  side : ∀ q, 0 < p.selected q → q.1 = head ∧ q.2.1 = lower

end Plan
end ATSP.Local
