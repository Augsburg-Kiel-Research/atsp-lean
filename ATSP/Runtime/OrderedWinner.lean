/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.OrderedTour
public import ATSP.Runtime.RetainSelect
public import ATSP.Deletion.Six
public import ATSP.Cover.Finite
import Mathlib.Tactic.NormNum

/-! # The tour at the winning orientation and rational endpoint

Both directions use precisely the retained trials of the adjusted schedule.
In the reverse direction, reverse the seed before the expansion and reverse
the final tour once. The endpoint test is shared by the two directions.
-/

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 240000
@[expose] public section
namespace ATSP.Runtime.Retain.Plan
open Finset Deletion Rank Network ATSP.Path Cslib.Algorithms.Lean.TSP
open ATSP.Prices.Compact (prices)

variable {V : Type} [DecidableEq V] [Fintype V] [BoxLP.Order V] {S : Finset V} {r : V}
    {L : List V} {c : DirectedMetric V} {E : BoxLP.Enumeration}
    {gen : Pivot.Generator V} {full : ∀ i, i ∈ L}

section
variable (t : Plan gen E r L full c S)

def back : Control (Ordered.mirror ∘ t.f) S :=
  Local.reverseControl t.G (fun i => Ordered.mirror_spec (t.f i))

structure Factories {B : Finset V} {x y : Amount V} {Y : Prices.Shore B → ℚ} {n : ℕ}
    {f : Fin n → Node x Y} {g : Fin n → Node y Y}
    (F : Control f S) (G : Control g S) (fees : Fin n → Local.Lines) where
  forward : Ordered.Factory F (fun i Q => fees i Q false)
  backward : Ordered.Factory G (fun i Q => fees i Q true)

abbrev Maker := Factories t.G t.back t.fees

theorem forward_rates (i : Fin t.n) :
    Local.Oriented t.G i (fun Q => t.fees i Q false) :=
  (t.fees_spec i).generic.direct

theorem backward_rates (i : Fin t.n) :
    Local.Oriented t.back i (fun Q => t.fees i Q true) :=
  (t.fees_spec i).generic.reverse (g := Ordered.mirror ∘ t.f)
    (fun j => Ordered.mirror_spec (t.f j)) t.valid.sys

theorem back_pattern {q : Scale.Test} (hq : q ∈ Scale.tests (Local.thresholds t.G)) :
    Local.ValidPattern t.back (Scale.patternQ (Local.thresholds t.G) q) q.1 (1/q.1) :=
  Local.rev_pattern (g := Ordered.mirror ∘ t.f) (fun i => Ordered.mirror_spec (t.f i)) hq

/-- Only the winning branch constructs a ledger and calls the flow solver. -/
def response (m : Maker t) {q : Scale.Test} (hq : q ∈ Scale.tests (Local.thresholds t.G))
    (o : Bool) (u : V) (l : List V) : List V :=
  if o then
    ((m.backward (t.back_pattern hq)).run L full (Sparse.edge_eq t.a.2 {r})
      r u (u :: l).reverse.tail).reverse
  else
    (m.forward (Local.valid_pattern hq)).run L full (Sparse.edge_eq t.a.2 {r}) r u l

theorem response_spec (m : Maker t) {q : Scale.Test}
    (hq : q ∈ Scale.tests (Local.thresholds t.G)) (o : Bool)
    {u : V} {l : List V} (hs : S = (u :: l).toFinset) (walk : SupportWalk t.a.1 u u l)
    (len : l.length ≤ 3 * Fintype.card V) :
    let ys := t.response m hq o u l
    Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l + (q.1*t.optimum + t.bill q o) := by
  have le := (Scale.mem_tests hq).2.1
  cases o with
  | false =>
    exact (m.forward (Local.valid_pattern hq)).run_spec L full (Sparse.edge_eq t.a.2 {r})
      r t.valid.sys walk.2 len hs t.valid.bounded le
  | true =>
    have w : Route t.a.1 univ u u l := ⟨walk,fun _ _ => mem_univ _⟩
    obtain ⟨k,hk,eq,hcost⟩ := Rooted.turn_route (prices t.a.2 {r}) w
    have seed : S = (u :: k).toFinset := by rw [eq,List.toFinset_reverse,hs]
    have length : k.length ≤ 3 * Fintype.card V := by
      have hh := congrArg List.length eq
      simp only [List.length_cons,List.length_reverse] at hh
      omega
    have sys := Local.reverse_system t.valid.sys t.G.feasible
    obtain ⟨ham,cost⟩ := (m.backward (t.back_pattern hq)).run_spec L full
      (Sparse.edge_eq t.a.2 {r}) r sys hk.walk.2 length seed
      (fun e => t.valid.bounded (e.2,e.1)) le
    have hp : price (reverseMetric c).cost (rev t.a.1) = t.optimum := reverse_price _ _
    have tail : (u :: l).reverse.tail = k := congrArg List.tail eq.symm
    simp only [response,ite_true,tail]
    refine ⟨reverse_hamiltonian ham,(Deletion.reverse_cost c r r _).trans_le ?_⟩
    rw [hp,walk_cost sys hk.walk,add_sub_cancel_right,hcost] at cost
    rw [walk_cost t.valid.sys walk,add_sub_cancel_right]
    exact cost

/-- Select the endpoint against the actual optimal objective returned by the LP. -/
def seededTour (m : Maker t) (u : V) (l : List V) : List V :=
  t.response m (t.minimal t.optimum).1 (t.endpoint t.optimum).2 u l

theorem seeded_estimate (m : Maker t) {u : V} {l : List V}
    (hs : S = (u :: l).toFinset) (walk : SupportWalk t.a.1 u u l)
    (len : l.length ≤ 3 * Fintype.card V) :
    let ys := t.seededTour m u l
    Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l +
        (207907096/100000000 * t.optimum +
         (717/200+4/100000000) * (t.optimum - paid (prices t.a.2 {r}) S)) := by
  obtain ⟨ham,cost⟩ := t.response_spec m (t.minimal t.optimum).1
    (t.endpoint t.optimum).2 hs walk len
  have hb := t.bound t.optimum_nonneg
  dsimp only at hb
  rw [t.total] at hb
  exact ⟨ham,cost.trans (add_le_add le_rfl hb)⟩

theorem seeded_spec (m : Maker t) {u : V} {l : List V}
    (hs : S = (u :: l).toFinset) (walk : SupportWalk t.a.1 u u l)
    (len : l.length ≤ 3 * Fintype.card V) :
    let ys := t.seededTour m u l
    Hamiltonian r r ys ∧
      walkCost c.cost r ys r ≤ charge c.cost u l + 5664071/1000000 * t.optimum := by
  obtain ⟨ham,cost⟩ := t.response_spec m (t.minimal t.optimum).1
    (t.endpoint t.optimum).2 hs walk len
  exact ⟨ham,cost.trans (add_le_add le_rfl t.tour_bound)⟩

end

variable (t : Plan gen E r L full c {r}) (m : Maker t)

def tour : List V := t.seededTour m r []

theorem tour_spec : Hamiltonian r r (t.tour m) ∧
    walkCost c.cost r (t.tour m) r ≤ 5664071/1000000 * t.optimum := by
  have w : SupportWalk t.a.1 r r [] := ⟨List.isChain_singleton _,rfl⟩
  obtain ⟨ham,cost⟩ := t.seeded_spec m (by simp) w (Nat.zero_le _)
  rw [charge,zero_add] at cost
  exact ⟨ham,cost⟩

theorem guarantee : Cover.Guarantee c r (t.tour m) (5664071/1000000) := by
  obtain ⟨ham,cost⟩ := t.tour_spec m
  exact ⟨ham,fun y hy => cost.trans (mul_le_mul_of_nonneg_left (t.optimal y hy) (by norm_num))⟩

end ATSP.Runtime.Retain.Plan
