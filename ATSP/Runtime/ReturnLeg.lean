/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Runtime.Shortest
public import ATSP.Path.ReturnWalks

/-! # Constructing the returning legs of the prescribed path

The first exit with no external endpoint labels the closing arc. A ticket
for a middle walk retains the whole selected walk. Every other nonclosing
ticket can use a shortest directed support walk. This needs reachability
only for the two endpoints of the ticket, even with zero tolls.
-/

set_option synthInstance.maxSize 4096
@[expose] public section
namespace ATSP.Runtime.Return
open Finset Path Path.Rooted Prices Network

variable {V : Type*} [DecidableEq V] [Fintype V] {s t : V} {x : Amount V}
    {hx : PathFeasible s t x} {R : Finset V} {Y : Shore {s,t} → ℚ}
    {vs : List V} {edge : V → V → ℚ}

/-- Scan the positive exit labels, including the terminal exit. -/
def close (xs : List (Crossing hx R)) :=
  xs.find? (fun a => decide (a.2.val.2 = none))

theorem close_spec (hr : Representatives x R) {xs : List (Crossing hx R)}
    (complete : ∀ a, a ∈ xs) :
    ∃ r, close xs = some r ∧ r.2.val.2 = none := by
  obtain ⟨r,h⟩ := closing_label hx hr
  cases e : close xs with
  | none =>
    have hn := List.find?_eq_none.mp e r (complete r)
    exact (hn (decide_eq_true h)).elim
  | some a =>
    unfold close at e
    have he := List.find?_some e
    exact ⟨a,rfl,of_decide_eq_true he⟩

/-- Directed departure and arrival sites on the original vertex set. -/
def leave : Option (Crossing hx R) → V
  | none => t
  | some a => a.2.val.1.val

def enter : Option (Crossing hx R) → V
  | none => t
  | some a => if a.2.val.2 = none then s else a.2.val.2.getD t

variable (C : Chain hx R) (P : ReturnPlan hx R)

def endpoints : Ticket C → V × V
  | .inl a => (leave a, enter a)
  | .inr (.inl a) => (leave (some a), (P.middle a.1).start.val)
  | .inr (.inr (.inl a)) => ((P.middle (C.next a.1)).stop.val, enter (some a))
  | .inr (.inr (.inr (.inl v))) => ((P.middle v).start.val, (P.middle v).stop.val)
  | .inr (.inr (.inr (.inr a))) => (a.2.val.1.val, enter (some a.1))

theorem endpoints_eq (e : Ticket C) :
    endpoints C P e = (address P (ticket C e).1, address P (ticket C e).2) := by
  have he (a : Crossing hx R) : enter (some a) = Rooted.locate t (arr (some a),true) := by
    by_cases h : a.2.val.2 = none <;> simp [enter,Rooted.locate,arr,h,first,dep]
  rcases e with (_|a)|a|a|v|a
  · rfl
  · exact Prod.ext rfl (he a)
  · rfl
  · exact Prod.ext rfl (he a)
  · rfl
  · exact Prod.ext rfl (he a.1)

/-- Only a middle ticket carries required intermediate visits. -/
def middle : Ticket C → Option (List V)
  | .inr (.inr (.inr (.inl v))) => some (P.middle v).path
  | _ => none

def leg (vs : List V) (edge : V → V → ℚ) (e : Ticket C) : List V :=
  match middle C P e with
  | some l => l
  | none =>
    let p := endpoints C P e
    (Paths.shortest vs x univ edge p.1 p.2).getD []

variable {C P} {T : Path.Table x Y} {d : Metrics x}

theorem leg_spec (full : ∀ i, i ∈ vs) (he : edge = toll Y)
    (hr : Representatives x R) (hd : Internal Y d) (hy : ∀ A, 0 ≤ Y A)
    {r : Crossing hx R} (h : r.2.val.2 = none) (e : Ticket C) (hne : e ≠ .inl (some r)) :
    let l := leg C P vs edge e
    let u := address P (ticket C e).1
    let v := address P (ticket C e).2
    SupportWalk x u v l ∧ Network.charge (toll Y) u l ≤ receipt C P T d e ∧
      demand C P e ⊆ (u :: l).toFinset ∧
      (l.length < Fintype.card V ∨ ∃ w, l = (P.middle w).path) := by
  subst edge
  rcases em (∃ w, e = .inr (.inr (.inr (.inl w)))) with ⟨w,rfl⟩|hn
  · exact ⟨(P.middle w).route.walk,le_rfl,Subset.rfl,.inr ⟨w,rfl⟩⟩
  have ht : middle C P e = none ∧ demand C P e = ∅ := by
    rcases e with a|a|a|v|a
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact (hn ⟨v,rfl⟩).elim
    · exact ⟨rfl,rfl⟩
  obtain ⟨l,hw,hc,_⟩ := Rooted.realize C P T d hr hd hy r h e hne
  have route : Route x univ _ _ l := ⟨hw,fun i _ => mem_univ i⟩
  obtain ⟨m,hm,le⟩ := Paths.shortest_bound full hy route
  obtain ⟨hm',len⟩ := Paths.shortest_route hm
  simp only [leg,ht.1,endpoints_eq,hm,Option.getD_some,ht.2]
  exact ⟨hm'.walk,le.trans hc,empty_subset _,.inl len⟩

end ATSP.Runtime.Return
