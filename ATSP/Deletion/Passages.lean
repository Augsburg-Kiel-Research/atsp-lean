/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ATSP.Deletion.Splits
public import ATSP.Network.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The compulsory walk and two optional passages at scale two

All three gates can change their locations independently. The charge
bounds apply before any rounding decision is known. -/

@[expose] public section
namespace ATSP.Deletion
open Finset Path Network

variable {V U E : Type*} [DecidableEq V] [Fintype V] {B : Finset V}
    {x : Amount V} {Y : Prices.Shore B → ℚ} {π : V → ℚ} {c : DirectedMetric V}
    {n : ℕ} {f : Fin n → Node x Y} {L : Fin n → ℚ}

/-- Gate 0 is compulsory. Gates 1 and 2 are the outside and private
passages, with zero fractional amount on a high node. -/
abbrev Gate (n : ℕ) := Fin n × Fin 3

def gateCost (f : Fin n → Node x Y) (L : Fin n → ℚ) (g : Gate n) : ℚ :=
  if g.2 = 0 then (f g.1).W + 2 * L g.1 else L g.1

def demand (f : Fin n → Node x Y) (g : Gate n) : Finset V :=
  if g.2 = 0 then ((f g.1).i :: (f g.1).l).toFinset else ∅

def gateLoad (d e : Fin n → ℚ) (g : Gate n) : ℚ :=
  if g.2 = 0 then 1 else if e g.1 < 1 / 2 then 2 * d g.1 else 0

theorem gate_bill (f : Fin n → Node x Y) (L d e : Fin n → ℚ) :
    ∑ g, gateCost f L g * gateLoad d e g =
      ∑ i, cap (f i).W (L i) (d i) (e i) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_succ,gateCost,gateLoad,cap]
  split_ifs <;> ring

theorem passage (diam : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i))
    (g : Gate n) {a b : V} (ha : a ∈ (f g.1).zone) (hb : b ∈ (f g.1).zone) :
    ∃ l, Route x (f g.1).zone a b l ∧ charge (Path.toll Y) a l ≤ gateCost f L g ∧
      demand f g ⊆ (a :: l).toFinset := by
  by_cases h : g.2 = 0
  swap
  · obtain ⟨l,hl,hw⟩ := (diam g.1).bounded _ ha _ hb
    exact ⟨l,hl,by simpa [gateCost,h],by simp [demand,h]⟩
  let p := f g.1
  obtain ⟨l,hl,hw⟩ := (diam g.1).bounded _ ha _ p.route.start
  obtain ⟨r,hr,hv⟩ := (diam g.1).bounded _ p.route.stop _ hb
  refine ⟨l ++ (p.l ++ r),hl.append (p.route.append hr),?_,?_⟩
  · rw [hl.walk.charge_append,p.route.walk.charge_append,gateCost,ite_eq_left h]
    change _ + (p.W + _) ≤ p.W + _
    linarith only [hw,hv]
  · rw [demand,ite_eq_left h]
    intro i hi
    apply List.mem_toFinset.mpr
    rw [← List.cons_append]
    rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl|hm
    · exact List.mem_append_left _ (Cover.Interval.last_mem hl.walk)
    · exact List.mem_append_right _ (List.mem_append_left _ hm)

variable [Fintype E] {A : Gates U E (Gate n)}

/-- Ordinary wire paths and their incidence with the gates. The path of
a zero-length connection may be empty. -/
structure Wires (A : Gates U E (Gate n)) (f : Fin n → Node x Y) where
  base : U → V
  left : E → V
  right : E → V
  leg : E → List V
  start : ∀ i j, (A.wire i).1 = .inl j → 0 < A.amount i → left i = base j
  stop : ∀ i j, (A.wire i).2 = .inl j → 0 < A.amount i → right i = base j
  path : ∀ i, 0 < A.amount i → SupportWalk x (left i) (right i) (leg i)
  input : ∀ i g, (A.wire i).2 = .inr g → 0 < A.amount i → right i ∈ (f g.1).zone
  output : ∀ i g, (A.wire i).1 = .inr g → 0 < A.amount i → left i ∈ (f g.1).zone

def Wires.price (w : Wires A f) (i : E) := charge (Path.toll Y) (w.left i) (w.leg i)

def Wires.geometry (w : Wires A f)
    (diam : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i)) :
    Gates.Geometry A x Y w.price (gateCost f L) where
  base := w.base
  left := w.left
  right := w.right
  leg := w.leg
  demand := demand f
  area := fun g => (f g.1).zone
  start := w.start
  stop := w.stop
  path := w.path
  price := fun _ _ => le_rfl
  between := by
    intro g i j hi hj hi' hj'
    obtain ⟨l,hl,hw,hd⟩ := passage diam g (w.input i g hi hi') (w.output j g hj hj')
    exact ⟨l,hl,hw,hd⟩

theorem Wires.plan [Fintype U] (w : Wires A f) (r : V) (sys : Prices.System 0 (Prices.arcCost c) x Y π)
    (diam : ∀ i, Diameter x Y (f i).zone (f i).i (f i).j (L i))
    {Z : Finset V} (links : Gates.Links (w.geometry diam) Z)
    {d e : Fin n → ℚ} (load : A.load = gateLoad d e) :
    ∃ p : Plan V c, p.price = (∑ i, w.price i * A.amount i) +
      ∑ i, cap (f i).W (L i) (d i) (e i) := by
  obtain ⟨p,hp⟩ := (w.geometry diam).plan r sys links
  exact ⟨p,by rw [hp,load,gate_bill]⟩

end ATSP.Deletion
