/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Local.Capacity
public import ATSP.Deletion.Schedule
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The local cost obligation, including a moved walk -/

@[expose] public section
noncomputable section
namespace ATSP.Scaled
open Finset Network Deletion

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] {B : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {τ : ℚ} {cap : Local.Port V → ℚ}

abbrev core (V : Type*) : Local.G V := .inl none
abbrev swing (V : Type*) : Local.G V := .inl (some true)

structure Tariff (V : Type*) where
  enter : V → Local.G V → ℚ
  leave : V → Local.G V → ℚ
  central : Local.G V → ℚ
  move : Bool
  transfer : ℚ

namespace Tariff
variable (a : Tariff V)

def total (p : Local.Plan cap τ) (σ : ℚ) : ℚ :=
  (∑ q, ∑ g, σ * p.arrive q g * a.enter q.2.2.2 g) +
  (∑ q, ∑ g, σ * p.depart q g * a.leave q.2.2.2 g) +
    ∑ g, a.central g * (σ * p.load g)

def host (used : Bool) : Local.G V := if a.move && used then swing V else core V

def shift (used : Bool) (g : Local.G V) : ℚ :=
  if a.move && used then
    (if g = swing V then a.transfer else 0) - (if g = core V then a.transfer else 0)
  else 0

def Covers (p : Local.Plan cap τ) (H : Node x Y) : Prop :=
  ∀ (used : Bool) (g : Local.G V) (q r : Local.Port V),
    0 < p.arrive q g → 0 < p.depart r g → (g = swing V → used = true) →
    ∃ l, Path.Route x H.zone q.2.2.2 r.2.2.2 l ∧
      charge (Path.toll Y) q.2.2.2 l ≤
        a.enter q.2.2.2 g + a.leave r.2.2.2 g + a.central g + a.shift used g ∧
      (g = a.host used → (H.i :: H.l).toFinset ⊆ (q.2.2.2 :: l).toFinset ∧
        ∃ i j, Path.Route x H.zone q.2.2.2 H.i i ∧ Path.Route x H.zone H.j r.2.2.2 j ∧
          l = i ++ (H.l ++ j))

end Tariff

end ATSP.Scaled
