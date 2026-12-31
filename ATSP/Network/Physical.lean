/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Network.Propagation
public import ATSP.Deletion.Passages
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # A unique physical arc and its two labelled ends

The physical segment numbered k is the only one with nonzero length.
All earlier stages are on the tail, all later stages on the head.
The two labels can be subdivided independently at the next region. -/

@[expose] public section
namespace ATSP.Network.Stages.Line
open Finset ATSP.Path Deletion

variable {V A G : Type*} {m n : ℕ} (L : Line V A G m) (k : Fin (m+1))

def left (e : Link A m) := if e.2 ≤ k then (L.arc e.1).1 else (L.arc e.1).2
def right (e : Link A m) := if e.2 < k then (L.arc e.1).1 else (L.arc e.1).2
def leg (e : Link A m) := if e.2 = k then [(L.arc e.1).2] else []
def base : Place V A m → V := Sum.elim id fun p => L.right k (p.1,p.2.castSucc)

theorem site (a : A) (i : Fin m) :
    L.left k (a,i.succ) = L.right k (a,i.castSucc) := by
  simp only [left,right]
  have h : i.succ ≤ k ↔ i.castSucc < k := by
    change i.val + 1 ≤ k.val ↔ i.val < k.val
    rfl
  simp only [h]

theorem start_place {e : Link A m} {p : Place V A m} (h : (L.wire e).1 = .inl p) :
    L.left k e = L.base k p := by
  obtain ⟨a,j⟩ := e
  cases j using Fin.cases with
  | zero =>
    rw [start] at h
    obtain rfl := Sum.inl.inj h
    exact ite_eq_left (Fin.zero_le k)
  | succ i =>
    rw [after,tap] at h
    cases he : L.action a i <;> simp [he] at h
    rw [← h]
    exact site _ _ _ _

theorem stop_place {e : Link A m} {p : Place V A m} (h : (L.wire e).2 = .inl p) :
    L.right k e = L.base k p := by
  obtain ⟨a,j⟩ := e
  cases j using Fin.lastCases with
  | last =>
    rw [stop] at h
    obtain rfl := Sum.inl.inj h
    exact ite_eq_right (not_lt.mpr (Fin.le_last _))
  | cast i =>
    rw [before,tap] at h
    cases he : L.action a i <;> simp [he] at h
    rw [← h]
    rfl

theorem supported {x : Amount V} (hs : ∀ a, 0 < L.amount a → 0 < x (L.arc a))
    (e : Link A m) (he : 0 < L.mass e) :
    SupportWalk x (L.left k e) (L.right k e) (L.leg k e) := by
  obtain ⟨a,j⟩ := e
  rcases lt_trichotomy j k with h|rfl|h
  · simp [left,right,leg,h,h.le,h.ne,SupportWalk,finish]
  · have := hs a he
    simpa [left,right,leg,SupportWalk,finish] using this
  · simp [left,right,leg,not_le.mpr h,not_lt.mpr h.le,h.ne',SupportWalk,finish]

theorem physical [Fintype A] (c : V → V → ℚ) :
    ∑ e, charge c (L.left k e) (L.leg k e) * L.mass e =
      ∑ a, c (L.arc a).1 (L.arc a).2 * L.amount a := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single k]
  · simp [leg,left,charge,mass]
  · intro j _ hj
    simp [leg,hj,charge]
  · simp

theorem input {e : Link A m} {g : G} (h : (L.wire e).2 = .inr g) :
    ∃ (i : Fin m) (g' : G), e.2 = i.castSucc ∧ L.action e.1 i = some (g,g') := by
  obtain ⟨a,j⟩ := e
  cases j using Fin.lastCases with
  | last => simp [stop] at h
  | cast i =>
    rw [before,tap] at h
    cases he : L.action a i with
    | none => simp [he] at h
    | some p =>
      simp [he] at h
      exact ⟨i,p.2,rfl,by rw [← h]; exact he⟩

theorem output {e : Link A m} {g : G} (h : (L.wire e).1 = .inr g) :
    ∃ (i : Fin m) (g' : G), e.2 = i.succ ∧ L.action e.1 i = some (g',g) := by
  obtain ⟨a,j⟩ := e
  cases j using Fin.cases with
  | zero => simp [start] at h
  | succ i =>
    rw [after,tap] at h
    cases he : L.action a i with
    | none => simp [he] at h
    | some p =>
      simp [he] at h
      exact ⟨i,p.1,rfl,by rw [← h]; exact he⟩

end ATSP.Network.Stages.Line

namespace ATSP.Network.Stages
open Finset ATSP.Path Deletion

variable {V A : Type*} [Fintype A] [DecidableEq V] [Fintype V] {m n : ℕ} {B : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {f : Fin n → Node x Y} {d e L : Fin n → ℚ}

/-- Fractional data for the ordinary construction. All obligations on
the stages are at individual labels or sums of known fractional amounts. -/
structure Routing (A : Type*) [Fintype A] (m : ℕ) (f : Fin n → Node x Y)
    (d e : Fin n → ℚ) where
  line : Line V A (Gate n) m
  center : Fin (m+1)
  flow : Circulation line.arc line.amount
  nn : ∀ a, 0 ≤ line.amount a
  supports : ∀ a, 0 < line.amount a → 0 < x (line.arc a)
  loads : line.Loads (gateLoad d e)
  positive : ∀ i, 0 ≤ d i ∧ d i ≤ e i
  sites : ∀ a i g g', line.action a i = some (g,g') → 0 < line.amount a →
    line.right center (a,i.castSucc) ∈ (f g.1).zone ∧
    line.left center (a,i.succ) ∈ (f g'.1).zone

namespace Routing
variable (R : Routing A m f d e)

def required (g : Gate n) : Bool := decide (g.2 = 0)

def network : Gates (Place V A m) (Link A m) (Gate n) :=
  R.line.gates (fixed := required) R.flow R.loads R.nn
    (by
      intro g
      have := R.positive g.1
      unfold gateLoad
      split_ifs <;> constructor <;> linarith)
    (by intro g hg; exact ite_eq_left (of_decide_eq_true hg))

def wires : Wires R.network f where
  base := R.line.base R.center
  left := R.line.left R.center
  right := R.line.right R.center
  leg := R.line.leg R.center
  start := fun _ _ h _ => R.line.start_place _ h
  stop := fun _ _ h _ => R.line.stop_place _ h
  path := R.line.supported R.center R.supports
  input := by
    rintro ⟨a,j⟩ g h hp
    obtain ⟨i,g',eq,hs⟩ := R.line.input h
    change j = _ at eq
    subst j
    exact (R.sites _ _ _ _ hs hp).1
  output := by
    rintro ⟨a,j⟩ g h hp
    obtain ⟨i,g',eq,hs⟩ := R.line.output h
    change j = _ at eq
    subst j
    exact (R.sites _ _ _ _ hs hp).2

theorem plan (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (diam : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i))
    {Z : Finset V} (links : Gates.Links (R.wires.geometry diam) Z) :
    ∃ p : Plan V c, p.price =
      (∑ a, Path.toll Y (R.line.arc a).1 (R.line.arc a).2 * R.line.amount a) +
       ∑ i, cap (f i).W (L i) (d i) (e i) := by
  obtain ⟨p,hp⟩ := R.wires.plan r sys diam links (show R.network.load = gateLoad d e from rfl)
  exact ⟨p,hp.trans (congrArg (· + _) (R.line.physical R.center (Path.toll Y)))⟩

end Routing
end ATSP.Network.Stages
