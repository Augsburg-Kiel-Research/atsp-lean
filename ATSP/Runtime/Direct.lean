/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.DecisionShort
public import ATSP.Local.Covers
public import ATSP.Runtime.BoundedRender
import Mathlib.Tactic.Linarith

/-! # Realizing a gate by shortest paths in a fixed order

For the host gate keep the order of the stored walk. It suffices to
bound its two connectors. Other gates use one shortest path. Both
local tariffs in the construction certify these connector bounds.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Expand
open Finset Prices Deletion Rank ATSP.Path Scaled Local Network

variable {V : Type*} [DecidableEq V] [Fintype V] {B T : Finset V}
    {x φ : Amount V} {Y : Shore B → ℚ} {τ L W U : ℚ} {H : Node x Y}
    {cap : Local.Port V → ℚ} {t : Tariff V}

/-- A concrete order of compulsory visits, in addition to the charge bound. -/
structure Direct (t : Tariff V) (p : Plan cap τ) (H : Node x Y) : Prop where
  covers : t.Covers p H
  connect : ∀ (used : Bool) (g : Local.G V) (q r : Local.Port V),
    0 < p.arrive q g → 0 < p.depart r g → (g = swing V → used = true) →
    g = t.host used →
    ∃ i j, Route x H.zone q.2.2.2 H.i i ∧ Route x H.zone H.j r.2.2.2 j ∧
      charge (ATSP.Path.toll Y) q.2.2.2 i + H.W + charge (ATSP.Path.toll Y) H.j j ≤
        t.enter q.2.2.2 g + t.leave r.2.2.2 g + t.central g + t.shift used g

theorem of_covers {p : Plan cap τ} (h : t.Covers p H) : Direct t p H := by
  refine ⟨h,fun used g q r hq hr hu hg => ?_⟩
  obtain ⟨l,_,le,via⟩ := h used g q r hq hr hu
  obtain ⟨i,j,hi,hj,rfl⟩ := (via hg).2
  rw [hi.walk.charge_append,H.route.walk.charge_append,← add_assoc] at le
  exact ⟨i,j,hi,hj,le⟩

theorem flat (p : Plan (capacity x φ H.zone) τ) (h : Diameter x Y H.zone H.i H.j L) :
    Direct ((Rates.flat H.W L).tariff false 0) p H :=
  of_covers (flat_covers p h)

theorem special {d : V → V → ℚ} (move : Bool) (p : Plan (capacity x φ H.zone) τ)
    (h : Venue H L W U d) (off : move = false → ∀ q, p.arrive q (swing V) = 0) :
    Direct (rateAt H W L U d move) p H :=
  of_covers (special_covers move p h off)

variable {vs : List V} {u v : V} {edge : V → V → ℚ} {l : List V}

def leg (vs : List V) (x : Amount V) (T : Finset V) (edge : V → V → ℚ) (u v : V) :=
  (Paths.shortest vs x T edge u v).getD []

theorem leg_spec (full : ∀ i, i ∈ vs) (hn : ∀ R, 0 ≤ Y R)
    (he : edge = ATSP.Path.toll Y) (h : Route x T u v l) :
    let m := leg vs x T edge u v
    Route x T u v m ∧ charge (ATSP.Path.toll Y) u m ≤ charge (ATSP.Path.toll Y) u l := by
  obtain ⟨m,hm,le⟩ := Paths.shortest_bound full hn h
  simp only [leg,he,hm,Option.getD_some]
  exact ⟨(Paths.shortest_route hm).1,le⟩

def expand (vs : List V) (x : Amount V) (T : Finset V) (edge : V → V → ℚ)
    (i j : V) (trail : List V) (u v : V) (host : Bool) :=
  let m := if host then leg vs x T edge u i ++ (trail ++ leg vs x T edge j v)
    else leg vs x T edge u v
  Decision.trim vs x T edge v univ u m

end ATSP.Runtime.Expand
